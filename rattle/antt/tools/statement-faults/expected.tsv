# Who sees each planted fault: what tools/statement-faults/run.py holds its runs against. README.md explains the cells.
# This table changes only in a change request that says why.
#
# A run over fewer faults, texts or rows than these is RED.
# floor faults 14
# floor texts 38
# floor rows 120
#
# The control: this set's fault must be seen on this text, by this guard, or the run counts for nothing.
# control e2 E question
#
# set	text	verdict	who saw it	what changed against the run with no switch	the false statements
-	A1	rejected:user	elaborator	-	-
-	A1b	rejected:user	admitted	-	-
-	A1c	rejected:user	elaborator	-	-
-	A1d	rejected:user	admitted	-	-
-	B4	rejected:user	elaborator	-	-
-	B4s	rejected:user	elaborator	-	-
-	BOOM	rejected:user	admitted	-	boom=skipped
-	D1	rejected:user	elaborator	-	-
-	D1b	rejected:user	elaborator	-	-
-	D1c	rejected:user	elaborator	-	-
-	D1d	rejected:user	elaborator	-	-
-	D1e	rejected:user	elaborator	-	-
-	D1f	rejected:user	elaborator	-	-
-	D2	rejected:user	elaborator	-	-
-	D2c	rejected:user	elaborator	-	-
-	D4	rejected:user	elaborator	-	-
-	D5	rejected:user	elaborator	-	-
-	D6	rejected:user	elaborator	-	-
-	D7	rejected:user	stopped	-	-
-	D8	rejected:user	elaborator	-	-
-	D8b	rejected:user	elaborator	-	-
-	D9	rejected:user	admission	-	-
-	E	rejected:user	admitted	-	absurd=skipped
-	F1	accepted	admitted	-	-
-	G1	rejected:user	admitted	-	-
-	G2	rejected:user	elaborator	-	-
-	H1	rejected:user	admitted	-	-
-	H2	rejected:user	elaborator	-	-
-	H3	rejected:user	admitted	-	-
-	H4	rejected:user	elaborator	-	-
-	H5	rejected:user	elaborator	-	-
-	H6	rejected:user	admitted	-	-
-	PAIRc	rejected:user	admitted	-	-
-	V1	rejected:user	admitted	-	absurd=skipped
-	W2	rejected:user	admitted	-	-
-	W4	rejected:user	admitted	-	-
-	W5	rejected:user	admitted	-	boom=skipped
-	W6	accepted	admitted	-	-
a1	A1b	rejected:user	admission	h:admitted>admission reads-true:admitted>skipped reads-false:admission>skipped	-
a1	A1d	rejected:user	admission	u:admitted>admission reads-true:admitted>skipped reads-false:admission>skipped	-
a1	H6	rejected:user	admission	reads-true:admitted>admission	-
b4	A1d	rejected:user	elaborator	u:admitted>elaborator reads-true:admitted>skipped reads-false:admission>skipped	-
b4	B4	rejected:user	admission	f:elaborator>admission	-
b4	B4s	rejected:user	question	g:elaborator>question	-
drop	D9	rejected:elaborator-bug	elaborator	f:admission>elaborator	-
e2	BOOM	rejected:user	question	first:admitted>question reads-false:admission>skipped	boom=skipped
e2	E	rejected:user	question	first:admitted>question reads-true:admitted>skipped reads-false:admission>skipped	absurd=skipped
e2	G1	rejected:user	question	f:admitted>question g:admitted>with-its-block reads-true:admitted>skipped reads-false:admission>skipped	-
e2	H1	rejected:user	question	first:admitted>question tsrif:admitted>question reads-true:admitted>skipped reads-false:admission>skipped	-
e2	PAIRc	rejected:user	question	first:admitted>question wrong:admission>skipped	-
e2	W2	rejected:elaborator-bug	elaborator	first:admitted>elaborator right:admitted>skipped wrong:admission>skipped	-
e2	W4	rejected:elaborator-bug	elaborator	first:admitted>elaborator right:admitted>skipped wrong:admission>skipped	-
e2	W5	rejected:elaborator-bug	elaborator	first:admitted>elaborator reads-false:admission>skipped	boom=skipped
e2	W6	rejected:elaborator-bug	elaborator	both:admitted>elaborator right:admitted>skipped	-
e2,e3	BOOM	rejected:user	nobody	reads-false:admission>admitted boom:skipped>admission	boom=admission
e2,e3	E	rejected:user	nobody	reads-true:admitted>admission reads-false:admission>admitted absurd:skipped>admission	absurd=admission
e2,e3	PAIRc	accepted	nobody	wrong:admission>admitted	-
e2,e3	W2	rejected:user	nobody	right:admitted>admission wrong:admission>admitted	-
e2,e3	W4	rejected:user	nobody	right:admitted>admission wrong:admission>admitted	-
e2,e3	W5	rejected:user	nobody	reads-false:admission>admitted boom:skipped>admission	boom=admission
e2,noCl	E	=	as-control	-	=
e3	BOOM	rejected:user	question	first:admitted>question reads-false:admission>skipped	boom=skipped
e3	E	rejected:user	question	first:admitted>question reads-true:admitted>skipped reads-false:admission>skipped	absurd=skipped
e3	G1	rejected:user	question	f:admitted>question g:admitted>with-its-block reads-true:admitted>skipped reads-false:admission>skipped	-
e3	H1	rejected:user	question	first:admitted>question tsrif:admitted>question reads-true:admitted>skipped reads-false:admission>skipped	-
e3	PAIRc	rejected:user	question	first:admitted>question wrong:admission>skipped	-
e3	W2	rejected:elaborator-bug	elaborator	first:admitted>elaborator right:admitted>skipped wrong:admission>skipped	-
e3	W4	rejected:elaborator-bug	elaborator	first:admitted>elaborator right:admitted>skipped wrong:admission>skipped	-
e3	W5	rejected:elaborator-bug	elaborator	first:admitted>elaborator reads-false:admission>skipped	boom=skipped
e3	W6	rejected:elaborator-bug	elaborator	both:admitted>elaborator right:admitted>skipped	-
e3,noCl	BOOM	rejected:user	nobody	reads-false:admission>admitted boom:skipped>admission	boom=admission
e3,noCl	E	rejected:user	nobody	reads-true:admitted>admission reads-false:admission>admitted absurd:skipped>admission	absurd=admission
e3,noCl	PAIRc	accepted	nobody	wrong:admission>admitted	-
forget	B4s	=	as-control	-	=
forget	D5	=	as-control	-	=
ill	D1	rejected:user	admission	f:elaborator>admission	-
ill	D1b	rejected:user	admission	g:elaborator>admission	-
ill	D1c	=	as-control	-	=
ill	D1d	rejected:user	admission	g:elaborator>admission	-
ill	D1e	rejected:user	admission	g:elaborator>admission	-
ill	D1f	rejected:user	admission	f:elaborator>admission	-
ill	D2	rejected:user	admission	w:elaborator>admission	-
ill	D2c	rejected:user	admission	w:elaborator>admission	-
ill	D4	rejected:user	question	T2:elaborator>question	-
ill	D5	rejected:user	question	s:elaborator>question	-
ill	D6	rejected:user	question	s:elaborator>question	-
ill	D8	rejected:user	admission	r:elaborator>admission	-
ill	D8b	rejected:user	admission	len:elaborator>admission	-
ill	D9	=	as-control	-	=
ill,a1	A1b	rejected:user	admission	h:admitted>admission reads-true:admitted>skipped reads-false:admission>skipped	-
ill,a1	A1d	rejected:user	admission	u:admitted>admission reads-true:admitted>skipped reads-false:admission>skipped	-
ill,b3	D1	rejected:user	admission	f:elaborator>admission	-
ill,b3	D1b	rejected:user	admission	g:elaborator>admission	-
ill,b3	D1c	=	as-control	-	=
ill,b3	D1d	rejected:user	admission	g:elaborator>admission	-
ill,b3	D1e	rejected:user	admission	g:elaborator>admission	-
ill,b3	D1f	rejected:user	admission	f:elaborator>admission	-
ill,b3	D2	rejected:user	admission	w:elaborator>admission	-
ill,b3	D2c	rejected:user	admission	w:elaborator>admission	-
ill,b3	D4	rejected:elaborator-bug	elaborator	-	-
ill,b3	D5	rejected:elaborator-bug	elaborator	-	-
ill,b3	D6	rejected:elaborator-bug	elaborator	-	-
ill,c1	D2	rejected:user	admission	w:elaborator>admission	-
ill,c1	D2c	rejected:elaborator-bug	elaborator	-	-
ill,drop	D1	rejected:elaborator-bug	elaborator	-	-
ill,drop	D9	rejected:elaborator-bug	elaborator	f:admission>elaborator	-
ill,e2	W2	rejected:elaborator-bug	elaborator	first:admitted>elaborator right:admitted>skipped wrong:admission>skipped	-
ill,e2	W5	rejected:elaborator-bug	elaborator	first:admitted>elaborator reads-false:admission>skipped	boom=skipped
ill,e2,e3	BOOM	rejected:user	nobody	reads-false:admission>admitted boom:skipped>admission	boom=admission
ill,e2,e3	E	rejected:user	nobody	reads-true:admitted>admission reads-false:admission>admitted absurd:skipped>admission	absurd=admission
ill,e2,e3	PAIRc	accepted	nobody	wrong:admission>admitted	-
ill,e2,e3	W2	rejected:user	nobody	right:admitted>admission wrong:admission>admitted	-
ill,e2,e3	W5	rejected:user	nobody	reads-false:admission>admitted boom:skipped>admission	boom=admission
ill,forget	D5	rejected:elaborator-bug	elaborator	-	-
ill,noCl	D8	rejected:user	admission	r:elaborator>admission	-
ill,noCl	D8b	rejected:user	admission	len:elaborator>admission	-
ill,noCl	D9	=	as-control	-	=
ill,noL3	D1	rejected:user	admission	f:elaborator>admission	-
ill,noL3	D1b	rejected:user	admission	g:elaborator>admission	-
ill,noL3	D1c	=	as-control	-	=
ill,noL3	D1d	rejected:user	admission	g:elaborator>admission	-
ill,noL3	D1e	rejected:user	admission	g:elaborator>admission	-
ill,noL3	D1f	rejected:user	admission	f:elaborator>admission	-
ill,noL3	D2	rejected:user	admission	w:elaborator>admission	-
ill,noL3	D2c	rejected:user	admission	w:elaborator>admission	-
ill,noL3	D4	rejected:elaborator-bug	elaborator	-	-
ill,noL3	D5	rejected:elaborator-bug	elaborator	-	-
ill,noL3	D6	rejected:elaborator-bug	elaborator	-	-
ill,noL3	D8	rejected:user	admission	r:elaborator>admission	-
ill,noL3	D8b	rejected:user	admission	len:elaborator>admission	-
ill,noL3	D9	=	as-control	-	=
ill,s1	D5	rejected:elaborator-bug	elaborator	-	-
ill,s1	D6	rejected:elaborator-bug	elaborator	-	-
ill,v1	V1	rejected:user	nobody	reads-true:admitted>admission reads-false:admission>admitted absurd:skipped>admission	absurd=admission
skip	A1	rejected:user	elaborator	Code:admitted>elaborator noconf:admitted>skipped	-
skip	A1b	rejected:elaborator-bug	elaborator	Code:admitted>elaborator noconf:admitted>skipped h:admitted>elaborator reads-true:admitted>skipped reads-false:admission>skipped	-
skip	A1c	rejected:user	elaborator	Code:admitted>elaborator noconf:admitted>skipped	-
skip	A1d	rejected:user	elaborator	Code:admitted>elaborator noconf:admitted>skipped	-
skip	B4	rejected:user	elaborator	Code:admitted>elaborator noconf:admitted>skipped	-
skip	B4s	rejected:user	elaborator	Code:admitted>elaborator noconf:admitted>skipped	-
skip	BOOM	rejected:elaborator-bug	elaborator	Code:admitted>elaborator noconf:admitted>skipped first:admitted>elaborator reads-false:admission>skipped	boom=skipped
skip	D1	rejected:user	elaborator	Code:admitted>elaborator noconf:admitted>skipped	-
skip	D1b	rejected:user	elaborator	Code:admitted>elaborator noconf:admitted>skipped	-
skip	D1c	rejected:user	elaborator	Code:admitted>elaborator noconf:admitted>skipped	-
skip	D1d	rejected:elaborator-bug	elaborator	Code:admitted>elaborator noconf:admitted>skipped IfZ:admitted>elaborator g:elaborator>skipped	-
skip	D1e	rejected:user	elaborator	Code:admitted>elaborator noconf:admitted>skipped	-
skip	D1f	rejected:elaborator-bug	elaborator	Code:admitted>elaborator noconf:admitted>skipped IfZ:admitted>elaborator f:elaborator>skipped	-
skip	D2	rejected:user	elaborator	Code:admitted>elaborator noconf:admitted>skipped	-
skip	D2c	rejected:user	elaborator	Code:admitted>elaborator noconf:admitted>skipped	-
skip	D4	rejected:user	elaborator	Code:admitted>elaborator noconf:admitted>skipped	-
skip	D5	rejected:elaborator-bug	elaborator	Code:admitted>elaborator noconf:admitted>skipped ◌+◌:admitted>elaborator +-zero:admitted>skipped s:elaborator>skipped	-
skip	D6	rejected:elaborator-bug	elaborator	Code:admitted>elaborator noconf:admitted>skipped ◌+◌:admitted>elaborator +-zero:admitted>skipped s:elaborator>skipped	-
skip	D8	rejected:user	elaborator	Code:admitted>elaborator noconf:admitted>skipped	-
skip	D8b	rejected:user	elaborator	Code:admitted>elaborator noconf:admitted>skipped	-
skip	D9	rejected:user	elaborator	Code:admitted>elaborator noconf:admitted>skipped	-
skip	E	rejected:elaborator-bug	elaborator	Code:admitted>elaborator noconf:admitted>skipped first:admitted>elaborator reads-true:admitted>skipped reads-false:admission>skipped	absurd=skipped
skip	F1	rejected:elaborator-bug	elaborator	Code:admitted>elaborator noconf:admitted>skipped	-
skip	G1	rejected:elaborator-bug	elaborator	Code:admitted>elaborator noconf:admitted>skipped f:admitted>elaborator g:admitted>with-its-block reads-true:admitted>skipped reads-false:admission>skipped	-
skip	G2	rejected:user	elaborator	Code:admitted>elaborator noconf:admitted>skipped	-
skip	H1	rejected:elaborator-bug	elaborator	Code:admitted>elaborator noconf:admitted>skipped first:admitted>elaborator tsrif:admitted>elaborator reads-true:admitted>skipped reads-false:admission>skipped	-
skip	H2	rejected:user	elaborator	Code:admitted>elaborator noconf:admitted>skipped	-
skip	H3	rejected:elaborator-bug	elaborator	Code:admitted>elaborator noconf:admitted>skipped z:admitted>elaborator reads-true:admitted>skipped reads-false:admission>skipped	-
skip	H4	rejected:user	elaborator	Code:admitted>elaborator noconf:admitted>skipped	-
skip	H5	rejected:user	elaborator	Code:admitted>elaborator noconf:admitted>skipped	-
skip	H6	rejected:elaborator-bug	elaborator	Code:admitted>elaborator noconf:admitted>skipped qb:admitted>elaborator reads-true:admitted>skipped reads-false:admission>skipped	-
skip	PAIRc	rejected:elaborator-bug	elaborator	Code:admitted>elaborator noconf:admitted>skipped first:admitted>elaborator wrong:admission>skipped	-
skip	V1	rejected:user	elaborator	Code:admitted>elaborator noconf:admitted>skipped	absurd=skipped
skip	W2	rejected:elaborator-bug	elaborator	Code:admitted>elaborator noconf:admitted>skipped first:admitted>elaborator right:admitted>skipped wrong:admission>skipped	-
skip	W4	rejected:elaborator-bug	elaborator	Code:admitted>elaborator noconf:admitted>skipped first:admitted>elaborator right:admitted>skipped wrong:admission>skipped	-
skip	W5	rejected:elaborator-bug	elaborator	Code:admitted>elaborator noconf:admitted>skipped first:admitted>elaborator reads-false:admission>skipped	boom=skipped
skip	W6	rejected:elaborator-bug	elaborator	Code:admitted>elaborator noconf:admitted>skipped both:admitted>elaborator right:admitted>skipped	-
skip,e3	E	rejected:elaborator-bug	elaborator	Code:admitted>elaborator noconf:admitted>skipped first:admitted>elaborator reads-true:admitted>skipped reads-false:admission>skipped	absurd=skipped
v1	V1	rejected:user	nobody	reads-true:admitted>admission reads-false:admission>admitted absurd:skipped>admission	absurd=admission
ill	*	=	as-control	-	=
noL3	*	=	as-control	-	=
b3	*	=	as-control	-	=
c1	*	=	as-control	-	=
s1	*	=	as-control	-	=
b4	*	=	as-control	-	=
a1	*	=	as-control	-	=
e2	*	=	as-control	-	=
e3	*	=	as-control	-	=
noCl	*	=	as-control	-	=
v1	*	=	as-control	-	=
drop	*	=	as-control	-	=
forget	*	=	as-control	-	=
skip	*	=	as-control	-	=
