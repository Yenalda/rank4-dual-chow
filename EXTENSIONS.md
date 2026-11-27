# Strict interlacing with coplanar or pairwise skew long lines

[Prior work and scope](PRIOR-WORK.md) records the earlier real-rootedness results and the scope of the interlacing claims.

**Yenalda, with ChatGPT (OpenAI Codex).** 27 November 2026.

Yenalda directed the research and set the publication criteria. ChatGPT (OpenAI Codex) developed and checked the incidence arguments and drafted the note. Priority is unestablished.

**Theorem.** Let $M$ be a finite simple matroid of rank four. Call a line *long* if it has at least three points. Suppose that all long lines lie in one plane, or that the union of any two long lines has rank four. Then the dual Chow and dual right augmented Chow polynomials have simple negative real zeros, and the zeros of the cubic strictly interlace those of the quartic.

In particular, the theorem applies whenever there are at most two long lines. If there are no long lines, any plane contains all of them vacuously, and the case is also covered by the [equal-line-size theorem](https://github.com/Yenalda/rank4-dual-chow). The result extends the [one-long-line argument](ONE-LONG-LINE.md). Caiolo–Ferroni–Hoster give the flag formulas in Theorem 4.9 and establish real-rootedness of both polynomials for uniform matroids in Corollary 6.11. Davis gives rank-five counterexamples to the proposed general real-rootedness. Adler's supplement addresses real-rootedness of the nonaugmented polynomial in rank four. The present argument uses the flag formulas and elementary incidence counts to prove strict interlacing in the stated families. [Original paper](https://arxiv.org/html/2605.28474v1#Thmtheorem4.9) · [Davis](https://github.com/1337isnot1337/solved-conjectures/issues/111) · [Adler](https://teapawt.net/keithadler)

## A formula valid in rank four

Use $n,L,h$ for the numbers of points, lines and planes. For each plane $Q$, write $k_Q$ for its number of points, $j_Q$ for its number of lines, and $R_Q=\sum_{\ell\subseteq Q}(|\ell|-2)$. Set

$$b=\sum_Q k_Q,\qquad j=\sum_Q j_Q,\qquad T=\sum_Q R_Q,\qquad R=\sum_\ell(|\ell|-2),\qquad d=n-2-R.$$

If $f_S$ counts flags of proper flats of ranks $S$, then $f_{12}=2L+R$ and $f_{123}=2j+T$. Taking the alternating sums $\beta_S$ of the flag counts as in Theorem 4.9 gives

$$\begin{aligned}
A&=\beta_{123}=j-b+h+T-E, & C&=\beta_2=L-1,\\
D&=\beta_{13}+\beta_{23}=j+b-2h-L-n+2, & E&=\beta_{12}=C-d.
\end{aligned}$$

Consequently the interlacing determinant is

$$DE-AC=E(b-2h-n+1)+\sum_Q \bigl[C(k_Q-1-R_Q)-d j_Q\bigr]. \tag{1}$$

Every point lies in at least three distinct planes by extending it to a basis and choosing two more basis points in each of three ways. Every plane contains at least three points. It follows that $b\ge3n$ and $b\ge3h$, hence $b-2h-n+1\ge1$. We prove $E>0$ and that the sum in (1) is nonnegative in both families.

For later use, a plane with no long line has $j_Q=\binom{k_Q}2$. A plane whose only long line has $m$ points has $s=k_Q-m$ other points and satisfies

$$k_Q-1-R_Q=s+1,\qquad j_Q=1+ms+\binom s2\le(s+1)\bigl(m+(s-1)/2\bigr). \tag{2}$$

The line count uses the unique span of each pair. The upper bound follows by subtracting the left side from the right side, giving $m+(s-3)/2\ge0$.

## Pairwise skew long lines

Assume there are $r\ge1$ long lines of sizes $m_1,\ldots,m_r$. These lines are disjoint since the union of two intersecting lines has rank at most three. Let $t$ count points outside all of them. With $a=r-1$, pair counting gives

$$C=r-1+\sum_{i<j}m_i m_j+t\sum_i m_i+\binom t2,\qquad d=t+2a.$$

For every distinguished line size $m_i$ we have

$$C\ge d\bigl(m_i+(t+r-2)/2\bigr). \tag{3}$$

Indeed at $m_1=\cdots=m_r=3$ the difference of the two sides, doubled, is $7a^2+a+3at$. Increasing the distinguished size by one increases $C$ by $t+\sum_{j\ne i}m_j\ge t+3a\ge d$. Increasing any other size leaves the right side fixed and increases $C$. If $d=0$, then $E=C>0$. If $d>0$, the multiplier in (3) is greater than one, so $E>0$ in that case as well.

A plane with no long line contains at most one point of each long line, giving $k_Q\le t+r$. Inequality (3) gives $C\ge d k_Q/2$, so $C(k_Q-1)-d\binom{k_Q}2\ge0$. A plane containing a long line contains at most one of the long lines, since the union of two of them has rank four. If that line has size $m_i$, the number $s$ of other points in the plane is at most $t+r-1$. Then (2) and (3) give $d j_Q\le C(s+1)$. Every summand in (1) is nonnegative.

## Coplanar long lines

Let $Q$ contain all long lines. We may assume at least one long line. Let $U$ be their union, write $v=|U|$ and $t=n-v$, and set $d_0=v-2-R$. Thus $t\ge1$ and $d=t+d_0$. Write $c_0$ for the number of lines spanned by pairs in $U$, minus one. All such lines lie in $U$, since every long line is contained in $U$ and every other line has two points. All lines spanned by pairs with at least one point outside $U$ are distinct short lines. Therefore

$$C=c_0+vt+\binom t2.$$

Distinct rank-three flats intersect in a flat of rank at most two. A plane $P\ne Q$ therefore contains at most one long line. More precisely, if $P$ contains a line $\ell$ of $Q$, then $P\cap Q=\ell$. For any fixed line $\ell$ in $Q$, the planes through $\ell$ other than $Q$ partition the points outside $Q$. Each such point $x$ lies in the unique plane $\operatorname{cl}(\ell\cup\{x\})$.

### When $d\ge0$

Fix a long line of size $m$. The $m(v-m)$ pairs consisting of a point on that line and another in $U$ span lines different from the fixed one. Every line spanned by these pairs meets the fixed line in one point and counts $|\ell|-1$ times. Thus the excess of the pair count over the number of these lines is at most $R-(m-2)$. It follows that

$$c_0\ge m(v-m)-[R-(m-2)]\ge m d_0,$$

where the last inequality follows from $R-(m-2)\ge0$. Also $d_0\le v-m$. Consequently

$$C-d\bigl(m+(t-1)/2\bigr)\ge t(v-m)-d_0(t-1)/2\ge0. \tag{4}$$

This holds for every long line of size $m$. In particular, $C>d$ if $d>0$ and $E>0$ also when $d=0$.

A plane distinct from $Q$ that contains no long line meets $Q$ in at most two points, since an intersection of at least three points would contain a long line. Thus $k_P\le t+2$, and (4) implies $C\ge d k_P/2$. If $P$ contains one long line of size $m$, its other points lie outside $U$, giving $s\le t$. Equations (2) and (4) show that the summand of any such $P$ is nonnegative.

It remains to account for $Q$. Put $s=|Q\setminus U|$, and fix a long line of size $m$ in $Q$. Let $P_1,\ldots,P_p$ be all the other planes through that line, with $s_i=|P_i\setminus Q|$. Then $s+\sum_i s_i=t$. Sum the contributions in (1) from $Q,P_1,\ldots,P_p$. The sum of the factors multiplying $C$ is

$$v+s-1-R+\sum_i(s_i+1)=d+1+p.$$

The sum $J$ of their line counts satisfies

$$J=c_0+1+vs+\binom s2+\sum_i\left[1+ms_i+\binom{s_i}2\right]\le C+1+p.$$

This follows from $m\le v$ and $\binom s2+\sum_i\binom{s_i}2\le\binom t2$, since the latter counts pairs within the groups as well as pairs between them. The bundle therefore contributes at least $C(d+1+p)-d(C+1+p)=(1+p)E>0$.

### When $d<0$

Put $k=|Q|$, $u=n-k\ge1$, and $q=j_Q$. Because every pair with a point outside $Q$ spans a short line, $C=q-1+ku+\binom u2$. This time sum over $Q$ and all the other planes through any line of $Q$. For each of the $q$ lines, its associated planes partition the $u$ outside points. Planes associated to different lines are distinct because their intersection with $Q$ determines the line. Let $p$ be the total number of associated planes. If an associated plane has $s'$ points outside $Q$, its factor $k_P-1-R_P$ is $s'+1$, including when the common line has two points. The total factor multiplying $C$ is therefore

$$k-1-R+qu+p=d+1+u(q-1)+p.$$

For a line $\ell$ of $Q$, the associated planes have at least $1+|\ell|s'$ lines each, by joining its points to their outside points. Since $\sum_{\ell\subseteq Q}|\ell|=R+2q$, the total line count $J$ of the bundle satisfies

$$J\ge q+p+u(R+2q).$$

Since $d=k+u-2-R<0$, integrality gives $R-k\ge u-1$. Hence

$$J-C\ge p+1+u(R+2q-k)-\binom u2\ge0.$$

The bundle contributes $C[1+u(q-1)+p]+(-d)(J-C)>0$ in (1). Remaining planes contain at most one long line, so each $k_P-1-R_P$ is nonnegative. Since $d<0$, their summands are nonnegative as well. We also have $E=C-d>0$.

## From the determinant to the roots

We have established $DE>AC$. Independently, $A>0$ is the absolute Möbius number by the no-broken-circuit theorem, $C>0$ because a rank-four basis spans distinct lines, and $D>0$ by $j\ge L$ and $b\ge n+2h$. On applying the flag formulas with $z=x/(1+x)^2$, the cubic is $(1+x)^3(A+Dz)$ and the quartic is $(1+x)^4g(z)$ with $g(z)=A+(D+E)z+Cz^2$. The values $g(0)>0$, $g(-A/D)=A(AC-DE)/D^2<0$ and $g(-\infty)=+\infty$ place the two distinct negative zeros of $g$ on either side of the zero of $A+Dz$. Each of the intervals $(-\infty,-1)$ and $(-1,0)$ maps bijectively onto the negative half-line under $x\mapsto z$. Thus each interval contains two quartic zeros with a cubic zero strictly between them. The remaining cubic zero is $-1$, simple since $D>0$, and the quartic equals $C$ there. This gives the claimed strict interlacing.

## Examples and checks

Direct enumeration of flats from exact vector ranks gives the following examples. Here $e_i$ denotes the $i$th standard basis vector. The six vectors in the middle row are taken over $\mathbb Q$.

| Matroid | Long lines | $d$ | $(A,D,E,C)$ | $DE-AC$ |
| --- | --- | ---: | --- | ---: |
| $U_{2,3}\oplus U_{2,3}$ | Two skew lines | 2 | $(4,21,8,10)$ | 128 |
| $e_1,e_2,e_1+e_2,e_3,e_1+e_3,e_4$ | Two intersecting lines | 2 | $(4,22,8,10)$ | 136 |
| Fano plane with a coloop adjoined | Seven lines in one plane | $-1$ | $(8,34,14,13)$ | 372 |

[`Extensions.lean`](Extensions.lean) verifies the determinant identity, the skew bound at all sizes three, and the numerical bounds for the coplanar cases. The flat incidence counts, increase from size three, and transformation of zeros are proved above in prose.
