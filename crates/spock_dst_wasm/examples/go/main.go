// Go WASI guest (`GOOS=wasip1 GOARCH=wasm`): uses ONLY Go stdlib `time.Now()`,
// `time.Sleep()`, `crypto/rand`, AND goroutines + channels!
package main

import (
	"bufio"
	"crypto/rand"
	"encoding/binary"
	"fmt"
	"os"
	"strconv"
	"time"
)

func randU32() uint32 {
	var b [4]byte
	_, _ = rand.Read(b[:])
	return binary.LittleEndian.Uint32(b[:])
}

func main() {
	steps := 30
	if s := os.Getenv("SPOCK_STEPS"); s != "" {
		if n, err := strconv.Atoi(s); err == nil {
			steps = n
		}
	}
	buggy := false
	for _, a := range os.Args[1:] {
		if a == "--buggy" {
			buggy = true
		}
	}

	w := bufio.NewWriter(os.Stdout)
	defer w.Flush()

	start := time.Now()
	holder := 0
	expiresAt := 0

	fmt.Fprintln(w, `{"state":{"holder":0,"now":0,"expires_at":0}}`)

	for i := 0; i < steps; i++ {
		now := int(time.Since(start) / time.Second)
		choice := randU32() % 4
		node := int(randU32()%2) + 1

		switch choice {
		case 0:
			canAcquire := holder == 0 || now >= expiresAt
			if buggy {
				canAcquire = holder == 0 || now+5 >= expiresAt
			}
			if canAcquire {
				holder = node
				expiresAt = now + 10
				fmt.Fprintf(w, `{"action":"State::acquire","args":[%d],"state":{"holder":%d,"now":%d,"expires_at":%d}}`+"\n",
					node, holder, now, expiresAt)
				continue
			}
		case 1:
			if holder == node && now < expiresAt {
				expiresAt = now + 10
				fmt.Fprintf(w, `{"action":"State::renew","args":[%d],"state":{"holder":%d,"now":%d,"expires_at":%d}}`+"\n",
					node, holder, now, expiresAt)
				continue
			}
		case 2:
			if holder == node {
				holder = 0
				expiresAt = 0
				fmt.Fprintf(w, `{"action":"State::release","args":[%d],"state":{"holder":%d,"now":%d,"expires_at":%d}}`+"\n",
					node, holder, now, expiresAt)
				continue
			}
		}

		// Real goroutine + time.Sleep — warped instantly & deterministically by spock-dst-wasm!
		dt := int(randU32()%12) + 1
		done := make(chan struct{})
		go func(d time.Duration) {
			time.Sleep(d)
			close(done)
		}(time.Duration(dt) * time.Second)
		<-done

		after := int(time.Since(start) / time.Second)
		fmt.Fprintf(w, `{"action":"State::tick","args":[%d],"state":{"holder":%d,"now":%d,"expires_at":%d}}`+"\n",
			dt, holder, after, expiresAt)
	}
}
