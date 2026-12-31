// C WASI guest (`zig cc -target wasm32-wasi -O2`): uses ONLY POSIX/libc
// `clock_gettime`, `nanosleep`, and `getentropy`!
#include <stdint.h>
#include <stdio.h>
#include <stdlib.h>
#include <string.h>
#include <time.h>
#include <unistd.h>

static uint32_t rand_u32(void) {
    uint32_t v = 0;
    (void)getentropy(&v, sizeof(v));
    return v;
}

static int64_t mono_secs(const struct timespec *start) {
    struct timespec now;
    clock_gettime(CLOCK_MONOTONIC, &now);
    return (int64_t)(now.tv_sec - start->tv_sec);
}

int main(int argc, char **argv) {
    int steps = 30;
    const char *env_steps = getenv("SPOCK_STEPS");
    if (env_steps && *env_steps) steps = atoi(env_steps);

    int buggy = 0;
    for (int i = 1; i < argc; i++) {
        if (strcmp(argv[i], "--buggy") == 0) buggy = 1;
    }

    struct timespec start;
    clock_gettime(CLOCK_MONOTONIC, &start);

    int holder = 0;
    int64_t expires_at = 0;
    printf("{\"state\":{\"holder\":0,\"now\":0,\"expires_at\":0}}\n");

    for (int i = 0; i < steps; i++) {
        int64_t now = mono_secs(&start);
        uint32_t choice = rand_u32() % 4;
        int node = (int)(rand_u32() % 2) + 1;

        if (choice == 0) {
            int can_acquire = buggy ? (holder == 0 || now + 5 >= expires_at)
                                    : (holder == 0 || now >= expires_at);
            if (can_acquire) {
                holder = node;
                expires_at = now + 10;
                printf("{\"action\":\"State::acquire\",\"args\":[%d],\"state\":{\"holder\":%d,\"now\":%lld,\"expires_at\":%lld}}\n",
                       node, holder, (long long)now, (long long)expires_at);
                continue;
            }
        } else if (choice == 1) {
            if (holder == node && now < expires_at) {
                expires_at = now + 10;
                printf("{\"action\":\"State::renew\",\"args\":[%d],\"state\":{\"holder\":%d,\"now\":%lld,\"expires_at\":%lld}}\n",
                       node, holder, (long long)now, (long long)expires_at);
                continue;
            }
        } else if (choice == 2) {
            if (holder == node) {
                holder = 0;
                expires_at = 0;
                printf("{\"action\":\"State::release\",\"args\":[%d],\"state\":{\"holder\":%d,\"now\":%lld,\"expires_at\":%lld}}\n",
                       node, holder, (long long)now, (long long)expires_at);
                continue;
            }
        }

        // Real POSIX nanosleep — warped instantly by spock-dst-wasm!
        int dt = (int)(rand_u32() % 12) + 1;
        struct timespec req = { .tv_sec = dt, .tv_nsec = 0 };
        nanosleep(&req, NULL);
        int64_t after = mono_secs(&start);
        printf("{\"action\":\"State::tick\",\"args\":[%d],\"state\":{\"holder\":%d,\"now\":%lld,\"expires_at\":%lld}}\n",
               dt, holder, (long long)after, (long long)expires_at);
    }
    return 0;
}
