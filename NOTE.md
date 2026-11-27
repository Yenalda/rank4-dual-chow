# Interlacing for rank-four truncations with one long line

[Prior work and scope](PRIOR-WORK.md) records the earlier real-rootedness results and the scope of the interlacing claims.

Yenalda, with ChatGPT (OpenAI Codex). Local research note, 27 November 2026.

**Result.** Let $M$ be the rank-four truncation of $U_{2,m}\oplus U_{t,t}$, where $m,t\ge2$. The dual Chow and dual right augmented Chow polynomials of $M$ have simple negative real roots, and the roots of the former strictly interlace those of the latter. For $m\ge3$, the construction has a line of $m$ points and all other lines have two points. This complements our [equal-line-size case](https://github.com/Yenalda/rank4-dual-chow). The result is local and priority is unestablished.

## Flag counts and sign

Proper flats of the truncation are exactly the flats of rank at most three in the direct sum. Write $n=m+t$, $L=1+mt+\binom t2$ for the number of lines and $P=t+m\binom t2+\binom t3$ for the number of planes. There are $t$ planes containing the line from $U_{2,m}$, one for each free point. Each of these planes has $m+1$ points and $m+1$ lines. All other planes have three points and three lines. The seven flag counts relevant to [Caiolo–Ferroni–Hoster, Theorem 4.9](https://arxiv.org/html/2605.28474v1#Thmtheorem4.9) are consequently

| Ranks | Count |
| --- | --- |
| 1, 2, 3 taken individually | $n$, $L$, $P$ |
| 12 | $2L+m-2$ |
| 13 or 23 | $3P+(m-2)t$ |
| 123 | $6P+3(m-2)t$ |

For the last line, an ordinary plane contributes six point–line flags and a plane with the long line contributes $m+2m=3m$. Inclusion–exclusion gives the coefficients $A=\beta_{123}$, $D=\beta_{23}+\beta_{13}$, $E=\beta_{12}$ and $C=\beta_2$:

$$A=P+(m-1)t-L+1,\quad D=4P+(2m-5)t-L-m+2,\quad E=L-t-1,\quad C=L-1.$$

Set $u=m-2$ and $s=t-2$. Expanding yields

$$12(DE-AC)=228+550s+488s^2+203s^3+40s^4+3s^5 +u(288+618s+453s^2+138s^3+15s^4)+u^2(96+180s+102s^2+18s^3).$$

This is positive. As in the equal-line-size case, $A>0$ by the no-broken-circuit theorem, $C>0$ since a rank-four basis spans distinct lines, and $D>0$ since the point–plane incidence count $b$ satisfies $b\ge\max(3n,3P)\ge n+2P$, and the line–plane incidence count $j$ satisfies $j\ge L$. Thus $D=(j-L)+(b-n-2P)+2>0$. With $z=x/(1+x)^2$, the gamma polynomials are $A+Dz$ and $g(z)=A+(D+E)z+Cz^2$. We have $g(-A/D)=A(AC-DE)/D^2<0$, $g(0)=A>0$ and $g(z)\to+\infty$ as $z\to-\infty$. Hence the two negative, distinct roots of $g$ enclose $-A/D$ strictly. The map $z=x/(1+x)^2$ is a bijection to the negative half-line on each of $(-\infty,-1)$ and $(-1,0)$. The remaining cubic root is $-1$, simple because $D>0$, whereas the quartic takes value $C>0$ there. This proves strict interlacing.

[`OneLine.lean`](OneLine.lean) checks the expansion and strict positivity. [`check_flags.py`](check_flags.py) independently enumerates small matroids’ flats from the rank function. The general flag counts and the root argument are proved in prose. The related [work on the rank-five counterexample and the non-augmented rank threshold](https://itsdavis.com/solved-conjectures/results/caiolo-ferroni-hoster/) is credited independently.
