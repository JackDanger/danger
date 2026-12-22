A row: file, declaration, status, E, K, the largest kernel task, the largest phases of E, peak bytes of elaboration and of the kernel.
--- the index: what a limit says
E4Whole --memory-limit 256MiB whole: ResourceLimit: in the kernel's check of it (a second elaboration, cut short, found no fault: it was elaborating the text at 38:9–38:13): the task's values outgrew the memory limit (256MiB per task; the default is 8GiB): if the computation is genuinely this large, raise the limit; usually it unfolds much further than was meant — of that elaboration's 296970 steps, 99% went to comparisons (unification) (antt's JSON report has the figures, under `steps.phases`): the cost is in comparing two terms or types, which is where a computation that blows up shows — it stopped while comparing two types: the type expected of that text is `Id St (run (pow2 20) s0) s1`, and that text's own type is `Id St (run (pow2 20) s0) (run (pow2 20) s0)`, each as it stood when the comparison began, definitions not unfolded; `--memory-limit SIZE` sets the memory limit
E4Whole --memory-limit 256MiB whole: note: the kernel's check of this declaration met the memory limit. antt then elaborated it again to look for a fault, and stopped after 296970 steps with none found: what is said above about that stop comes from that run. A higher memory limit may admit the declaration or show a fault
in its elaboration (it was elaborating the text at 4:5–4:9): stopped at the step limit (50000000 steps a task, the default): it had taken only 25 steps, and one operation alone was charged more than the 49999975 left. A higher limit helps only if it covers that charge; some charges pass every limit (antt's docs/slow-checks.md, "One charge too large") — it stopped while comparing two types: the type expected of that text is `Id ℕ (2 ^ 2000000000) (2 ^ 2000000000 + 0)`, and that text's own type is `Id ℕ (2 ^ 2000000000) (2 ^ 2000000000)`, each as it stood when the comparison began, definitions not unfolded; `--step-limit N` sets the step limit
in its elaboration (it was elaborating the text at 4:5–4:9): stopped at the step limit (50000000000 steps a task, where the default is 50000000): it had taken only 25 steps, and one operation alone was charged more than the 49999999975 left. A higher limit helps only if it covers that charge; some charges pass every limit (antt's docs/slow-checks.md, "One charge too large") — it stopped while comparing two types: the type expected of that text is `Id ℕ (2 ^ 2000000000) (2 ^ 2000000000 + 0)`, and that text's own type is `Id ℕ (2 ^ 2000000000) (2 ^ 2000000000)`, each as it stood when the comparison began, definitions not unfolded; `--step-limit N` sets the step limit
--- the index, a chain (declaration, E, K, zonking steps, unknowns created)
none16	170	22	27	0
level16	173	22	27	0
none64	535	50	77	0
level64	538	50	77	0
none256	1995	159	277	0
level256	1995	159	277	0
where16	195	24	10	0
path16	740	87	42	0
plain16	643	49	32	0
--- the index, look 2
E5OneProdLast plain: inst loop pow2 prod univ ◌+◌
E5OneBoxLast plain: inst univ
E5UseBoxLast long_line: univ univ.@unfolding loop loop.@unfolding pow2 pow2.@unfolding prod prod.@unfolding ◌+◌ ◌+◌.@unfolding inst inst.@unfolding
(antt check --timings on the core text of E5OneProdLast's plain: item, kind, steps, interfaces read, bodies read, their names)
toys.E5OneProdLast.@{plain}	def	0	0	0	
toys.E5OneProdLast.plain.@unfolding	def	18738	6	6	toys.E5OneProdLast.univ,toys.E5OneProdLast.inst,toys.E5OneProdLast.prod,toys.E5OneProdLast.pow2,toys.E5OneProdLast.loop,toys.E5OneProdLast.◌+◌
toys.E5OneProdLast.plain	def	12	8	0	
--- entry 0 (H_V_S, E, K: H helpers, V further variables, S uses of trans in each)
E0Where	16_4_8	2658	126
E0Where	2_4_8	458	28
E0Where	32_4_8	5165	238
E0Where	4_4_8	773	42
E0Where	8_0_8	1265	68
E0Where	8_16_8	1438	73
E0Where	8_4_2	545	39
E0Where	8_4_32	4665	175
E0Where	8_4_8	1403	70
E0Where	8_64_8	1948	87
E0Section	16_4_8	3016	319
E0Section	2_4_8	426	53
E0Section	32_4_8	5976	623
E0Section	4_4_8	796	91
E0Section	8_0_8	1341	156
E0Section	8_16_8	2086	201
E0Section	8_4_2	799	142
E0Section	8_4_32	4639	278
E0Section	8_4_8	1536	167
E0Section	8_64_8	4173	327
E0Where	w8_4_8	admitted	1403	70	12	terms 85% unification 11% signature 1%	8728	760
E0Mutual	block6	admitted	425	74	21	terms 35% clauses 29% confirmation 21%	30376	3464
E0Mutual	block9	admitted	495	80	21	terms 42% clauses 25% confirmation 19%	30544	3464
E0Mutual	block12	admitted	560	86	21	terms 48% clauses 22% confirmation 17%	30712	3464
E0Mutual	lifted12	admitted	365	60	12	clauses 41% confirmation 30% signature 13%	29880	1720
E0Mutual	the sum over ^(g|lifted)	938	268
E0Shut	under_where	admitted	30	25	13	zonking 50% signature 33% terms 16%	424	464
E0Shut	lifted_refused	rejected TypeMismatch	48	13	13	signature 54% terms 20% zonking 14%	568	480
E0Shut	lifted_named	admitted	35	36	23	zonking 51% signature 34% terms 14%	424	496
E0Shut	lifted_line	admitted	30	25	13	zonking 50% signature 33% terms 16%	424	472
unused by s8_4_8_h2: v1 v2 v3 v4
--- entry 1
E1Fun	go	admitted	155	37	19	signature 57% terms 17% unification 14%	4112	1672
E1Fun	fun6	admitted	380	57	39	terms 57% signature 24% zonking 12%	8648	5288
E1Fun	fun8	admitted	438	61	43	terms 61% signature 21% zonking 12%	9752	6024
E1Fun	fun10	admitted	495	66	48	terms 63% signature 18% zonking 13%	10856	6760
E1Fun	fun12	admitted	553	70	52	terms 67% signature 16% zonking 13%	11960	7496
E1Fun	fun16	admitted	665	79	61	terms 70% signature 13% zonking 13%	14168	8968
E1Fun	written12	admitted	533	64	46	terms 66% signature 17% zonking 13%	11960	6472
E1Fun	written16	admitted	645	72	54	terms 69% signature 14% zonking 12%	14168	7944
E1Fun	helper12	admitted	500	61	43	terms 66% signature 18% zonking 13%	11608	6640
E1Fun	partly12	admitted	3398	311	293	unification 81% terms 9% zonking 6%	90448	33112
E1Slow	slow8	admitted	190	22	13	terms 51% signature 30% zonking 18%	4880	1984
E1Slow	slow16	admitted	273	27	14	terms 60% signature 20% zonking 19%	6288	2688
E1Slow	slow18	admitted	293	28	15	terms 60% zonking 20% signature 18%	6640	2864
E1Written	written16	admitted	273	27	14	terms 59% signature 20% zonking 20%	6288	2688
E1Written	ends16	admitted	273	27	14	terms 59% signature 20% zonking 20%	6288	2688
E1Written	partly16	admitted	273	27	14	terms 60% signature 20% zonking 19%	6288	2688
E1Clause	clause16	admitted	715	76	41	confirmation 39% clauses 23% terms 19%	49728	6832
E1Clause	clause_written16	admitted	715	76	41	confirmation 39% clauses 24% terms 19%	49728	6832
--- entry 2
E2Long	by_clauses	admitted	2005	105	50	confirmation 36% terms 31% unification 21%	29944	6312
E2Long	by_flat_elim	admitted	1850	53	41	zonking 36% terms 34% unification 23%	23488	4544
E2Long	body	admitted	970	49	38	terms 55% unification 21% zonking 21%	7376	3856
E2Long	hoisted	admitted	188	33	14	confirmation 43% clauses 23% signature 17%	17816	2592
E2Long	by_where	admitted	1308	70	38	terms 72% unification 16% confirmation 4%	24024	3856
E2Long	by_let	admitted	2115	106	51	confirmation 37% terms 32% unification 19%	40480	6464
E2Long	nested_clauses	admitted	2055	111	54	confirmation 36% terms 30% unification 20%	42120	6824
E2Long	nested_elim	admitted	2123	112	56	zonking 46% terms 30% unification 19%	32592	6784
E2Recursive	sum_slow	admitted	1123	101	47	unification 34% confirmation 22% zonking 22%	18272	11616
E2Recursive	seen	admitted	710	45	26	zonking 56% unification 26% terms 16%	4464	3672
E2Recursive	sum_hoisted	admitted	135	29	11	confirmation 44% clauses 25% zonking 14%	12304	976
E2Recursive	sum_elim	admitted	1115	48	29	zonking 41% unification 37% terms 18%	17376	4496
E2Recursive	sum_refused	rejected NotStructural	20	0	0	signature 75% clauses 25% confirmation 0%	776	0
E2Recursive sum_refused: NotStructural: the call `sum_refused r` is not structural: at no argument is what it passes a proper part of that argument's own pattern. It passes a variable that a case of an `elim` binds, and only the clause's own patterns count; write a clause for each case of the `elim`, with the case's pattern in place of the variable that the `elim` matches on: `f (suc n) = elim n [ … | suc m ↦ f m ]` becomes `f (suc (suc m)) = f m`
E2Many	bare32	admitted	2135	242	177	confirmation 68% clauses 22% terms 4%	215080	21496
E2Many	clauses32	admitted	1800	213	147	confirmation 48% clauses 35% terms 15%	209240	18136
E2Many	named32	admitted	783	60	49	clauses 61% zonking 24% terms 13%	196400	4824
E2Many	bare64	admitted	4158	476	365	confirmation 68% clauses 22% terms 4%	424488	47864
E2Many	clauses64	admitted	3483	438	326	confirmation 48% clauses 35% terms 15%	411480	47920
E2Many	named64	admitted	1518	106	95	clauses 62% zonking 23% terms 12%	386352	8920
E2Index	flip_value	admitted	978	119	62	clauses 49% confirmation 22% signature 13%	99488	11160
E2Index	flip_patterns	admitted	2715	633	567	clauses 74% zonking 11% confirmation 7%	365968	91864
E2Clause	f4	admitted	325	37	15	confirmation 34% unification 28% terms 20%	11392	2400
E2Clause	f8	admitted	490	49	21	unification 39% confirmation 28% terms 22%	12352	3424
E2Clause	f12	admitted	655	61	27	unification 41% confirmation 28% terms 22%	13312	4448
E2Clause	f16	admitted	1093	101	52	unification 34% zonking 22% confirmation 21%	16480	12320
E2Clause	f20	admitted	1348	119	64	unification 35% zonking 23% confirmation 21%	17440	16672
--- entry 4
E4Whole	short	admitted	60	30485	30468	signature 76% zonking 20% terms 3%	656	3684520
E4Whole	whole	admitted	63	1947413	1947398	signature 60% zonking 31% terms 7%	280	244137176
E4Whole --step-limit 50000000	whole	admitted	63	1947413	1947398	signature 60% zonking 31% terms 7%	280	244137176
E4Cut	split	admitted	413	175	63	confirmation 34% unification 24% clauses 18%	27728	3928
E4Cut	seg0	admitted	70	524396	524382	zonking 42% terms 35% signature 21%	504	58732032
E4Cut	seg1	admitted	70	524396	524382	zonking 42% terms 35% signature 21%	504	58732032
E4Cut	seg2	admitted	70	524396	524382	zonking 42% terms 35% signature 21%	504	58732032
E4Cut	seg3	admitted	70	524396	524382	zonking 42% terms 35% signature 21%	504	58732032
E4Cut	half0	admitted	105	24	13	terms 48% zonking 19% signature 16%	1208	1160
E4Cut	half1	admitted	105	24	13	terms 48% zonking 19% signature 16%	1208	1160
E4Cut	whole	admitted	165	61	46	terms 47% zonking 25% signature 18%	1448	3816
E4Cut	the sum over .	2423	2098037
E4Doubling	the sum over .	14699	3319
E4Place	as_body	admitted	80	32867	32849	signature 56% zonking 37% terms 6%	856	3682552
E4Place	in_let	admitted	65635	32867	32849	unification 99% signature 0% zonking 0%	4186088	3682648
E4Place	in_where	admitted	133	32990	32926	terms 42% signature 31% zonking 26%	960	3682072
E4Place	in_clause	admitted	283	65930	32931	confirmation 40% clauses 26% zonking 16%	12008	3683112
node (node (node (node (node (node (node (node (node (node (node (node (node (node (node (node (node (node (node (node (node (node (node (node (node (node (node (node (node (node (node (node (node (node (node (node (node (node (node (node leaf leaf) (node leaf leaf)) (node (node leaf leaf) (node leaf leaf))) (node (node (node leaf leaf) (node leaf leaf)) (node (node leaf leaf) (node leaf leaf)))) (node (node (node (node leaf leaf) (node leaf leaf)) (node (node leaf leaf) (node leaf leaf))) (node (node (node leaf leaf) (node leaf leaf)) (node (node leaf leaf) (node leaf leaf))))) (node (node (node (node (node leaf leaf) (node leaf leaf)) (node (node leaf leaf) (node leaf leaf))) (node (node (node leaf leaf) (node leaf leaf)) (node (node leaf leaf) (node leaf leaf)))) (node (node (node (node leaf leaf) (node leaf leaf)) (node (node leaf leaf) (node leaf leaf))) (node (node (node leaf leaf) (node leaf leaf)) (node (node leaf leaf) (node leaf leaf)))))) (node (node (node (node (node (node leaf leaf) (node leaf leaf)) (node (node leaf leaf) (node leaf leaf))) (node (node (node leaf leaf) (node leaf leaf)) (node (node leaf leaf) (node leaf leaf)))) (node (node (node (node leaf leaf) (node leaf leaf)) (node (node leaf leaf) (node leaf leaf))) (node (node (node leaf leaf) (node leaf leaf)) (node (node leaf leaf) (node leaf leaf))))) (node (node (node (node (node leaf leaf) (node leaf leaf)) (node (node leaf leaf) (node leaf leaf))) (node (node (node leaf leaf) (node leaf leaf)) (node (node leaf leaf) (node leaf leaf)))) (node (node (node (node leaf leaf) (node leaf leaf)) (node (node leaf leaf) (node leaf leaf))) (node (node (node leaf leaf) (node leaf leaf)) (node (node leaf leaf) (node leaf leaf))))))) (node (node (node (node (node (node (node leaf leaf) (node leaf leaf)) (node (node leaf leaf) (node leaf leaf))) (node (node (node leaf leaf) (node leaf leaf)) (node (node leaf leaf) (node leaf leaf)))) (node (node (node (node leaf leaf) (node leaf leaf)) (node (node leaf leaf) (node leaf leaf))) (node (node (node leaf leaf) (node leaf leaf)) (node (node leaf leaf) (node leaf leaf))))) (node (node (node (node (node leaf leaf) (node leaf leaf)) (node (node leaf leaf) (node leaf leaf))) (node (node (node leaf leaf) (node leaf leaf)) (node (node leaf leaf) (node leaf leaf)))) (node (node (node (node leaf leaf) (node leaf leaf)) (node (node leaf leaf) (node leaf leaf))) (node (node (node leaf leaf) (node leaf leaf)) (node (node leaf leaf) (node leaf leaf)))))) (node (node (node (node (node (node leaf leaf) (node leaf leaf)) (node (node leaf leaf) (node leaf leaf))) (node (node (node leaf leaf) (node leaf leaf)) (node (node leaf leaf) (node leaf leaf)))) (node (node (node (node leaf leaf) (node leaf leaf)) (node (node leaf leaf) (node leaf leaf))) (node (node (node leaf leaf) (node leaf leaf)) (node (node leaf leaf) (node leaf leaf))))) (node (node (node (node (node leaf leaf) (node leaf leaf)) (node (node leaf leaf) (node leaf leaf))) (node (node (node leaf leaf) (node leaf leaf)) (node (node leaf leaf) (node leaf leaf)))) (node (node (node (node leaf leaf) (node leaf leaf)) (node (node leaf leaf) (node leaf leaf))) (node (node (node leaf leaf) (node leaf leaf)) (node (node leaf leaf) (node leaf leaf)))))))) (node (node (node (node (node (node (node (node leaf leaf) (node leaf leaf)) (node (node leaf leaf) (node leaf leaf))) (node (node (node leaf leaf) (node leaf leaf)) (node (node leaf leaf) (node leaf leaf)))) (node (node (node (node leaf leaf) (node leaf leaf)) (node (node leaf leaf) (node leaf leaf))) (node (node (node leaf leaf) (node leaf leaf)) (node (node leaf leaf) (node leaf leaf))))) (node (node (node (node (node leaf leaf) (node leaf leaf)) (node (node leaf leaf) (node leaf leaf))) (node (node (node leaf leaf) (node leaf leaf)) (node (node leaf leaf) (node leaf leaf)))) (node (node (node (node leaf leaf) (node leaf leaf)) (node (node leaf leaf) (node leaf leaf))) (node (node (node leaf leaf) (node leaf leaf)) (node (node leaf leaf) (node leaf leaf)))))) (node (node (node (node (node (node leaf leaf) (node leaf leaf)) (n…
src/E4Shared.antt: big: its normal form is over 1 MiB long, counting what a print leaves out, so only a beginning is printed, which the whole print may spell otherwise. `--whole` prints all of it
src/E4Shared.antt: big: printed as 10 definition(s); as a graph the value has 41 node(s)
Same	same	admitted	20	101	89	signature 65% zonking 25% terms 10%	264	6816
--- entry 5
E5UseBoxLast	long_line	admitted	88	50814	50801	terms 44% zonking 36% signature 19%	848	6696464
E5UseBoxLast	short_line	admitted	48	36	24	zonking 50% signature 35% terms 14%	840	672
E5UseBoxLast	univ_opens	admitted	63	27	14	signature 53% zonking 26% terms 19%	1792	664
E5UseBoxLast	by_lemma	admitted	110	85	72	terms 57% zonking 29% signature 13%	1264	1064
E5UseProdLast	long_line	admitted	88	50814	50801	terms 44% zonking 36% signature 19%	848	6696464
E5UseProdLast	short_line	admitted	48	36	24	zonking 50% signature 35% terms 14%	840	672
E5UseProdLast	univ_opens	admitted	63	27	14	signature 53% zonking 26% terms 19%	1792	664
E5UseProdLast	by_lemma	admitted	110	85	72	terms 57% zonking 29% signature 13%	1264	1064
E5OneBoxLast	univ_opens	admitted	55	17	13	signature 60% zonking 21% terms 18%	1584	648
E5OneBoxLast	inst_opens	admitted	50	17	12	signature 56% zonking 24% terms 20%	1640	736
E5OneBoxLast	unpack_opens	admitted	53	16	12	signature 58% zonking 22% terms 18%	1568	680
E5OneBoxLast	plain	admitted	38	16	12	signature 68% zonking 18% terms 13%	712	504
E5OneBoxLast	one_lemma	admitted	63	19	12	terms 52% signature 31% zonking 15%	1144	864
E5OneBoxLast	two_lemmas	admitted	80	20	12	terms 60% signature 25% zonking 15%	1360	1048
E5OneBoxLast	match_plain	admitted	35	16	12	signature 57% zonking 28% terms 14%	720	488
E5OneBoxLast	match_lemma	admitted	58	19	12	terms 56% signature 25% zonking 17%	1144	944
E5OneProdLast	univ_opens	admitted	55	17	13	signature 60% zonking 21% terms 18%	1584	648
E5OneProdLast	inst_opens	admitted	50	17	12	signature 56% zonking 24% terms 20%	1640	736
E5OneProdLast	unpack_opens	admitted	53	16	12	signature 58% zonking 22% terms 18%	1568	680
E5OneProdLast	plain	admitted	38	50747	50735	signature 68% zonking 18% terms 13%	712	6696264
E5OneProdLast	one_lemma	admitted	63	18752	18740	terms 52% signature 31% zonking 15%	1144	3543352
E5OneProdLast	two_lemmas	admitted	80	20	12	terms 60% signature 25% zonking 15%	1360	1048
E5OneProdLast	match_plain	admitted	35	50747	50735	signature 57% zonking 28% terms 14%	720	6696312
E5OneProdLast	match_lemma	admitted	58	19	12	terms 56% signature 25% zonking 17%	1144	944
E5Refused	same	admitted	38	6141880	6141868	signature 68% zonking 18% terms 13%	712	690079656
(file, declaration, E, K, from the cache that a check of the whole directory left)
E5UseBoxLast	long_line	88	50814	reused true
E5UseBoxLast	short_line	48	36	reused true
E5UseProdLast	long_line	88	50814	reused true
E5UseProdLast	short_line	48	36	reused true
--- entry 7
E7Open	o8	admitted	85	40	24	signature 71% terms 14% zonking 14%	1896	4840
E7Open	o12	admitted	105	50	33	signature 71% terms 14% zonking 14%	1976	6952
E7Open	o16	admitted	125	63	44	signature 72% zonking 16% terms 12%	2056	9096
E7Open	o24	admitted	158	87	64	signature 74% zonking 15% terms 9%	1784	13432
E7Open --step-limit 50000000	o24	admitted	158	87	64	signature 74% zonking 15% terms 9%	1784	13432
E7Function	o8	admitted	85	40	24	signature 71% terms 14% zonking 14%	1896	4392
E7Function	o12	admitted	105	50	33	signature 71% terms 14% zonking 14%	1976	6280
E7Function	o16	admitted	125	63	44	signature 72% zonking 16% terms 12%	2056	8200
E7Function	o24	admitted	158	87	64	signature 74% zonking 15% terms 9%	1784	12088
E7Elim	o8	admitted	85	36	20	signature 71% terms 14% zonking 14%	1896	2920
E7Elim	o12	admitted	105	45	28	signature 71% terms 14% zonking 14%	1976	4072
E7Elim	o16	admitted	125	56	37	signature 72% zonking 16% terms 12%	2056	5256
E7Elim	o24	admitted	158	77	54	signature 74% zonking 15% terms 9%	1784	7672
E7Let	o8	admitted	85	41	25	signature 71% terms 14% zonking 14%	1896	4544
E7Let	o12	admitted	105	52	35	signature 71% terms 14% zonking 14%	1976	6496
E7Let	o16	admitted	125	65	46	signature 72% zonking 16% terms 12%	2056	8480
E7Let	o24	admitted	158	91	68	signature 74% zonking 15% terms 9%	1784	12496
E7Value	c8	admitted	65	40	23	signature 63% terms 26% zonking 10%	744	4264
E7Value	c12	admitted	80	51	33	signature 72% zonking 15% terms 12%	464	6344
E7Value	c16	admitted	98	63	43	signature 72% zonking 15% terms 12%	512	8424
E7Value	c24	admitted	135	88	64	signature 72% zonking 16% terms 11%	608	12584
E7Value	o8	admitted	75	38	23	signature 64% terms 20% zonking 16%	1104	4360
E7Value	o12	admitted	90	50	33	signature 70% zonking 16% terms 13%	800	6448
E7Value	o16	admitted	110	62	43	signature 73% zonking 15% terms 10%	848	8528
E7Value	o24	admitted	148	86	64	signature 71% zonking 16% terms 11%	944	12688
E7Fuel	c64	admitted	30	34	21	signature 70% zonking 23% terms 6%	360	2800
E7Fuel	c256	admitted	30	34	21	signature 70% zonking 23% terms 6%	360	2800
E7Fuel	c1024	admitted	30	34	21	signature 70% zonking 23% terms 6%	360	2800
E7FuelLet	c64	admitted	30	35	22	signature 70% zonking 23% terms 6%	360	2800
E7FuelLet	c256	admitted	30	35	22	signature 70% zonking 23% terms 6%	360	2800
E7FuelLet	c1024	admitted	30	35	22	signature 70% zonking 23% terms 6%	360	2800
E7FuelElim	c64	admitted	30	33	20	signature 70% zonking 23% terms 6%	360	2184
E7FuelElim	c256	admitted	30	33	20	signature 70% zonking 23% terms 6%	360	2184
E7FuelElim	c1024	admitted	30	33	20	signature 70% zonking 23% terms 6%	360	2184
E7Field	first	admitted	1298	304	155	signature 66% zonking 32% terms 0%	480	56824
E7Field	first_seen	admitted	1320	304	155	signature 65% zonking 32% terms 1%	1248	56920
E7Field	first_let	admitted	1298	304	155	signature 66% zonking 32% terms 0%	480	56824
--- entry 9
E9Tree	simp8	admitted	12067	37	23	terms 99% signature 0% zonking 0%	3584	3504
E9Tree	simp12	admitted	187939	37	23	terms 99% signature 0% zonking 0%	3584	3504
E9Tree	simp17	admitted	6003440	37	23	terms 99% signature 0% zonking 0%	3584	3504
E9Tree	in_clause12	admitted	188224	96	49	terms 99% confirmation 0% clauses 0%	25920	7072
E9Tree	over_variable	admitted	355	35	21	terms 70% signature 18% zonking 11%	2976	3224
E9Tree	by_lemma17	admitted	118	20	14	signature 58% terms 22% zonking 16%	3656	1344
E9Tree	by_hand17	admitted	120	27	14	signature 55% terms 22% zonking 20%	4240	2304
E9Tree	simp_shut17	admitted	408	37	23	terms 71% signature 17% zonking 10%	3576	3496
E9Tree --step-limit 50000000	simp17	admitted	6003440	37	23	terms 99% signature 0% zonking 0%	3584	3504
E9Tree simp12 tactic_calls: {"steps":187745,"tactic":"simp"}
E9Tree simp17 tactic_calls: {"steps":6003245,"tactic":"simp"}
