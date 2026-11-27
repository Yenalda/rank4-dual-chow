# Strict interlacing in rank four with one long line

[Prior work and scope](PRIOR-WORK.md) records the earlier real-rootedness results and the scope of the interlacing claims.

**Yenalda, with ChatGPT (OpenAI Codex).** 27 November 2026.

Yenalda directed the search and set the publication criteria. ChatGPT (OpenAI Codex) derived the incidence argument, drafted this note and checked the algebra in Lean. Local research note. Priority is unestablished.

**Theorem.** Let $M$ be a finite simple matroid of rank four with exactly one line containing at least three points. Then its dual Chow and dual right augmented Chow polynomials have simple negative real zeros, and the zeros of the cubic strictly interlace those of the quartic.

The theorem removes the truncation hypothesis of our [earlier one-line calculation](NOTE.md). It allows planes of four or more points that do not contain the long line. The [paper of Caiolo–Ferroni–Hoster](https://arxiv.org/html/2605.28474v1#Thmtheorem4.9) supplies the flag formulas. [Cinna Davis's result](https://github.com/1337isnot1337/solved-conjectures/issues/111) treats counterexamples in rank five.

## Line and plane incidences

Let the unique long line have $m$ points, with $t$ points outside it, so $n=m+t$. We have $m\ge3$ and $t\ge2$ since a rank-two flat plus one point has rank at most three. Let $L$ and $h$ be the numbers of lines and planes. Let $b$ count point–plane incidences, $j$ count line–plane incidences, and $p$ count the planes through the long line. All other lines contain two points. Thus

$$L=1+mt+\binom t2,\qquad f_{12}=2L+m-2,\qquad f_{123}=2j+(m-2)p.$$

Write $A=\beta_{123}$, $D=\beta_{13}+\beta_{23}$, $E=\beta_{12}$ and $C=\beta_2$, where the $\beta$ counts are the alternating sums of flag counts. Then

$$C=L-1=mt+\binom t2,\quad E=C-t,\quad A=j-b+h+(m-2)p-E,\quad D=j+b-2h-L-n+2.$$

In particular $E>0$. Expanding and collecting the terms indexed by planes gives

$$DE-AC=E(b-2h-n+1)+\sum_Q\left[C(k_Q-1-(m-2)\delta_Q)-t j_Q\right],$$

where $k_Q$ is the number of points in $Q$, $j_Q$ its number of lines, and $\delta_Q$ is 1 if it contains the long line and 0 otherwise.

Each point lies in at least three distinct planes, obtained from a basis through that point. Each plane contains at least three points. Hence $b\ge3n$ and $b\ge3h$, giving $b-2h-n+1\ge1$.

- A plane $Q$ without the long line contains at most one of its points. Thus $k_Q\le t+1$ and $j_Q=\binom{k_Q}2$. Its summand is $t(k_Q-1)(2m+t-1-k_Q)/2\ge0$.
- A plane $Q$ containing the long line has $s=k_Q-m$ points outside it, where $1\le s\le t-1$ since the plane is proper. Here $j_Q=1+ms+\binom{s}2$. Its summand is $t(m-1)+ts+t(s+1)(t-1-s)/2\ge0$.

Consequently $DE>AC$.

## Roots

The formulas of Caiolo–Ferroni–Hoster give $H^*(x)=(1+x)^3(A+Dz)$ and $F^*(x)=(1+x)^4g(z)$, with $z=x/(1+x)^2$ and $g(z)=A+(D+E)z+Cz^2$. The absolute Möbius number $A$ is positive by the no-broken-circuit theorem. Also $C>0$ and $D>0$, the latter because $j\ge L$ and $b\ge n+2h$.

We have $g(0)>0$, $g(-A/D)=A(AC-DE)/D^2<0$, and $g(z)\to+\infty$ as $z\to-\infty$. Thus $g$ has two distinct negative zeros that bracket $-A/D$ strictly. The map $x\mapsto x/(1+x)^2$ is a bijection from each of $(-\infty,-1)$ and $(-1,0)$ onto $(-\infty,0)$. The cubic has one further zero, $-1$, simple since $D>0$, whereas the quartic has value $C>0$ there. This yields strict interlacing.

## Example

Take the rational vector matroid on $e_1,e_2,e_1+e_2,e_3,e_4,e_1+e_3+e_4$, where the $e_i$ are the standard basis vectors. There is one line of three points, $\{e_1,e_2,e_1+e_2\}$. The plane spanned by $e_1,e_3,e_4$ has four points with every triple independent. Hence the matroid falls outside the earlier truncation family, in which every plane avoiding the long line has exactly three points. Direct enumeration using rational matrix ranks gives $(A,D,E,C)=(6,33,9,12)$ and $DE-AC=225$.

[`OneLongLine.lean`](OneLongLine.lean) checks both local bounds and the global algebraic implication. The matroid incidence and root arguments are proved above in prose.
