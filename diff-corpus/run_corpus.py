import csv,os,re,subprocess,sys,json,shutil,threading,time
from concurrent.futures import ThreadPoolExecutor
R=os.path.expanduser('~/stla-corpus'); S=sys.argv[1]; W=int(sys.argv[2]) if len(sys.argv)>2 else 8
OUT=R+'/results.jsonl'
CM=[os.path.join(a,f) for a,_,fs in os.walk(R+'/CommunityModules') for f in fs if f.endswith('.tla')] if os.path.isdir(R+'/CommunityModules') else []
def run(c,t=120,cwd=None):
    try:
        p=subprocess.run(c,cwd=cwd,capture_output=True,text=True,timeout=t); return p.returncode,p.stdout+p.stderr
    except subprocess.TimeoutExpired: return 124,'TIMEOUT'
def first(out):
    for l in out.splitlines():
        l=l.strip()
        if l and not l.startswith('warning'): return l[:300]
    return ''
LOCK=threading.Lock()
def repo(r,c):
    with LOCK:
        return _repo(r,c)
def _repo(r,c):
    d=R+'/repos/'+r.replace('/','__')
    if os.path.exists(d+'/.commit') and open(d+'/.commit').read().strip()==c: return d
    shutil.rmtree(d,ignore_errors=True); os.makedirs(d)
    run(['git','init','-q'],cwd=d)
    run(['git','remote','add','origin','https://github.com/'+r+'.git'],cwd=d)
    rc,o=run(['git','fetch','-q','--depth','1','origin',c],900,d)
    if rc: rc,o=run(['git','fetch','-q','origin',c],1800,d)
    if rc: rc,o=run(['git','fetch','-q','origin'],1800,d)
    if rc==0: rc,o=run(['git','checkout','-q','FETCH_HEAD'],300,d)
    if rc: return None
    open(d+'/.commit','w').write(c); return d
BS=chr(92)
SUMMARY=re.compile('^(?P<model>[^:]+): (ok, )?(?P<n>[0-9,]+) distinct states, depth (?P<d>[0-9]+)')
def case(row):
    r=row['repository']; c=row['commit']; m=row['module']; g=row['configuration']
    key=r+'|'+m+'|'+g
    rec={'key':key,'repository':r,'commit':c,'module':m,'configuration':g,'tlc_exit':row['TLC exit code'],'tlc_states':row['TLC distinct states'],'baseline':row['Spock 0.20.0 (migrate, then check --exact)'],'baseline_msg':row['first message of migrate']}
    d=repo(r,c)
    if not d: rec['outcome']='clone_failed'; return rec
    ma=os.path.join(d,m); ga=os.path.join(d,g)
    if not os.path.exists(ma): rec['outcome']='missing_module'; return rec
    for src in CM:
        dst=os.path.join(os.path.dirname(ma),os.path.basename(src))
        if not os.path.exists(dst):
            try: shutil.copyfile(src,dst)
            except Exception: pass
    os.makedirs('/tmp/corpus-out',exist_ok=True)
    mig='/tmp/corpus-out/'+str(abs(hash(key))%10**12)+'.spock'
    rc,out=run([S,'migrate',ma,ga,'-o',mig],120,d)
    if rc or not os.path.exists(mig):
        rec.update(outcome='migrate_fail',msg=first(out),rc=rc); return rec
    rc2,out2=run([S,'check','--exact','--workers','1','--no-config','--no-cache',mig],60,d)
    try: os.remove(mig)
    except OSError: pass
    if rc2==124: rec.update(outcome='timeout'); return rec
    v=None
    for line in out2.splitlines():
        mm=SUMMARY.match(line.strip())
        if mm: v=mm; break
    if not v: rec.update(outcome='check_error',msg=first(out2),rc=rc2); return rec
    n=int(v.group('n').replace(',',''))
    if v.group(2): verdict='ok'
    elif 'error: deadlock' in out2: verdict='deadlock'
    elif 'error: invariant' in out2: verdict='invariant'
    elif 'error:' in out2: verdict='property'
    else: verdict='unknown'
    rec.update(outcome='checked',verdict=verdict,states=n,depth=int(v.group('d')),rc=rc2)
    return rec
def main():
    rows=list(csv.DictReader(open(R+'/corpus.tsv'),delimiter=chr(9)))
    done=set()
    if os.path.exists(OUT):
        for l in open(OUT):
            try: done.add(json.loads(l)['key'])
            except Exception: pass
    todo=[x for x in rows if x['repository']+'|'+x['module']+'|'+x['configuration'] not in done]
    print('total',len(rows),'done',len(done),'todo',len(todo),flush=True)
    n=0
    with open(OUT,'a') as f, ThreadPoolExecutor(max_workers=W) as ex:
        for rec in ex.map(case,todo):
            f.write(json.dumps(rec)+chr(10)); f.flush(); n+=1
            if n%25==0: print('progress',n,'/',len(todo),flush=True)
    print('ALL-DONE',flush=True)
main()
