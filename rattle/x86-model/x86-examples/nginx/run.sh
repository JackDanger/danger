#!/bin/sh
# Copyright 2026 Anthropic PBC
# SPDX-License-Identifier: Apache-2.0
# ./run.sh serve keeps the server running until Ctrl-C.
cd "$(dirname "$0")" || exit
. ../common.sh
prepare
environment=OPENSSL_CONF=/dev/null
url=https://localhost:8443/

echo "Making a key and a certificate."
run "$root/usr/bin/openssl" req -x509 -newkey ec -pkeyopt group:P-256 -noenc \
  -subj /CN=localhost -addext subjectAltName=DNS:localhost \
  -keyout work/out/key.pem -out work/out/cert.pem

# Waits for the server, fetches the page and, unless serving, stops the server.
client() {
  until [ -s work/out/pid ]; do kill -0 $$ 2> /dev/null; sleep 1; done
  [ "$1" = serve ] || trap 'kill "$(cat work/out/pid)"' EXIT
  curl -q -sS --connect-timeout 3600 --noproxy '*' --compressed --cacert work/out/cert.pem $url | expect
  [ "$1" != serve ] || echo "Serving $url until Ctrl-C."
}

echo "Starting nginx."
client "${1:-}" &
# Started by root, nginx would look for the user nobody.
[ "$(id -u)" = 0 ] && user='user root;' || user=
options=--net
run "$root/usr/sbin/nginx" -p "$here" -c nginx.conf -g "$user"
wait $!
