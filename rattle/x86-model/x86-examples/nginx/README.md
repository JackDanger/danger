# nginx

Ubuntu's nginx 1.28 runs on the model and serves a page over TLS 1.3 to a client outside it.

    ./run.sh          # fetch the page once with curl and stop
    ./run.sh serve    # keep serving https://localhost:8443/ until Ctrl-C

1. OpenSSL 3.5 makes a P-256 key and a self-signed certificate: 21 million steps.
2. nginx starts and listens on 127.0.0.1:8443: 19 million steps, including its exit.
3. It answers a new connection: 3 million steps, about 10 seconds.

The whole run takes about 3 minutes. A browser warns about the certificate and then shows the page. `/NAME` greets NAME.

## What it exercises

- OpenSSL's assembly for elliptic curves, AES-GCM and SHA-2, chosen by the features of this machine's processor, and ML-KEM if the client offers it.
- Code generated at run time: PCRE2 compiles the pattern in `nginx.conf`.
- Threads: a pool reads the file and wakes the main thread.
- Sockets, `epoll` and signals, with HTTP/2 and gzip on top.

The checked page stays the same natively with PCRE2's compiler, the pool and gzip turned off.

## Not on the model

The client, and the kernel's TCP and files, which `x86-run` reaches on the host. nginx runs as one process, without its usual master and workers. curl must support TLS 1.3 and HTTP/2.
