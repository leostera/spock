"""Deliberately broken seat counter for the Spock v0.21 walkthrough."""

import json
import sys

for line in sys.stdin:
    request = json.loads(line)
    if request["op"] == "quit":
        break
    if request["op"] == "reset":
        reserved = 2
    else:
        # Bug: a reservation releases a seat, too.
        delta = -1
        reserved += delta
    print(json.dumps({"state": {"reserved": reserved}}), flush=True)
