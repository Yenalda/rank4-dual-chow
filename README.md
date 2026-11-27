# Strict interlacing for rank-four dual Chow polynomials with equal line sizes

[Prior work and scope](PRIOR-WORK.md) records the earlier real-rootedness results and the scope of the interlacing claims.

**[Yenalda](https://github.com/Yenalda), with ChatGPT (OpenAI Codex).** 27 November 2026.

**AI contribution.** Yenalda directed the research and set the publication criteria. ChatGPT (OpenAI Codex) helped explore the problem, developed the proof, and drafted the note and the Lean checks.

Research note for open review. We make no priority claim.

**Theorem.** Let $M$ be a finite simple rank-four matroid in which every rank-two flat contains the same number $k$ of points. Its dual Chow polynomial $H_M^*$ and its dual right augmented Chow polynomial $F_M^*$ both have simple negative real roots. The three roots of $H_M^*$ strictly interlace the four roots of $F_M^*$.

This covers all rank-four paving matroids (where $k=2$) as well as rank-four projective and affine geometries. The question is the rank-four restriction of the augmentation and interlacing statement accompanying [Caiolo–Ferroni–Hoster, Conjecture 7.3](https://arxiv.org/abs/2605.28474). Their Corollary 6.11 treats uniform matroids. [Cinna Davis's construction](https://itsdavis.com/solved-conjectures/results/caiolo-ferroni-hoster/) gives counterexamples at rank five. This note addresses the equal-line-size class in rank four.

## Extensions with long lines

The [companion theorem](EXTENSIONS.md) proves strict interlacing when all lines of at least three points lie in one plane, or when the union of every pair of such lines has rank four. This includes all configurations with at most two long lines. The [one-long-line note](ONE-LONG-LINE.md) gives a shorter argument in that case, starting from the [truncation calculation](NOTE.md).

A [further theorem](THREE-POINT-LINES.md) allows mixed coplanar and skew pairs when each plane has at most $(k+1)/2$ three-point lines, with $k$ its number of points and every line of the matroid of size at most three.

## Flag counts

Write $n,\ell,h$ for the numbers of points, lines and planes. Let $b$ count point–plane incidences and $j$ count line–plane incidences. Set

$$P=b-n-h+1,\qquad V=j-\ell.$$

For $S\subseteq\{1,2,3\}$, let $f_S$ be the number of flags of proper flats with rank set $S$, with $f_\varnothing=1$, and set $\beta_S=\sum_{T\subseteq S}(-1)^{|S|-|T|} f_T$. The remaining counts are $f_{12}=k\ell$ and $f_{123}=kj$, since every line has $k$ points. Hence

$$
\begin{aligned}
A&=\beta_{123}=(k-1)V-P,\\
C&=\beta_2=\ell-1,\\
D&=\beta_{23}+\beta_{13}=V-h+1+P,\\
E&=\beta_{12}=(k-1)\ell-n+1.
\end{aligned}
$$

With $z=x/(1+x)^2$, [Caiolo–Ferroni–Hoster, Theorem 4.9](https://arxiv.org/html/2605.28474v1#Thmtheorem4.9) gives

$$H_M^*(x)=(1+x)^3(A+Dz),\qquad F_M^*(x)=(1+x)^4(A+(D+E)z+Cz^2).$$

Here $A=\mu(\widehat 0,\widehat 1)>0$ by the no-broken-circuit theorem. Indeed the lexicographically first basis contains no broken circuit, so there is at least one basis counted by the absolute Möbius number. Also $C>0$ since a basis spans distinct lines. Every point belongs to at least three planes, obtained by choosing two of the other three elements in a basis through that point. Every plane contains at least three points. Thus $b\ge\max(3n,3h)\ge n+2h$, so $P\ge h+1$. Since $V\ge0$ (every line lies in a plane), $D>0$.

## The interlacing inequality

Every pair of points spans exactly one line. Consequently

$$\ell=\frac{n(n-1)}{k(k-1)},\qquad E=\frac{(n-1)(n-k)}{k}>0,$$

where $2\le k<n$ because a line is a proper flat. Let $n_Q$ be the number of points in a plane $Q$. Counting pairs within each plane and using $n_Q\le n-1$ gives

$$
V=\sum_Q\frac{n_Q(n_Q-1)}{k(k-1)}-\ell
\le \frac{n-1}{k(k-1)}(b-h)-\ell
=\frac{n-1}{k(k-1)}(P-1).
$$

The definitions give $(k-1)C-E=n-k>0$. Therefore

$$
\begin{aligned}
DE-AC
&=(E+C)P-E(h-1)-(n-k)V\\
&\ge (E+C)P-E(h-1)-\frac{E}{k-1}(P-1)\\
&\ge E(P-h+1)+\frac{E}{k-1}>0.
\end{aligned}
$$

## From the inequality to the roots

Put $g(z)=A+(D+E)z+Cz^2$. Since $g(0)=A>0$, $g(-A/D)=A(AC-DE)/D^2<0$, and $g(z)\to+\infty$ as $z\to-\infty$, its roots are distinct and satisfy $z_-<-A/D<z_+<0$. The map $x\mapsto x/(1+x)^2$ is a decreasing bijection from $(-\infty,-1)$ onto $(-\infty,0)$ and an increasing bijection from $(-1,0)$ onto the same interval. Each branch therefore puts a root of $H_M^*$ strictly between two roots of $F_M^*$. The remaining root of $H_M^*$ is $-1$ and is simple, since $H_M^*(x)=(1+x)(A(1+x)^2+Dx)$. Also $F_M^*(-1)=C>0$. This proves the strict interlacing.

For a nonuniform paving example, take $U_{3,4}\oplus U_{1,1}$. The gamma coefficients $(A,D,E,C)$ are $(3,19,6,9)$, giving $DE-AC=87$. For $\operatorname{PG}(3,2)$, they are $(64,132,56,34)$, giving $DE-AC=5216$.

## Lean check

[`RankFourDualChow.lean`](RankFourDualChow.lean) checks the algebraic determinant identity, its strict sign from the incidence inequalities, and the evaluation at the linear gamma root. The flag-counting and root arguments are given above in mathematical prose. With `elan` and Git installed, run `lake update`, `lake exe cache get Mathlib/Basic/Real/Basic.lean Mathlib/Tactic/FieldSimp.lean Mathlib/Tactic/Linarith.lean Mathlib/Tactic/Ring.lean`, then `lake build`.
