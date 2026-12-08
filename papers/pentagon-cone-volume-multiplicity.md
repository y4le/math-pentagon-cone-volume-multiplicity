# Pentagons with the same cone-volume measure: five for regular normals, seven for rational normals

Yale Thomas

> **Author and AI disclosure.** Yale Thomas is an amateur, not a trained mathematician. This
> work was developed with heavy AI assistance from the Gemini, Claude and Codex model families,
> covering conjecture development, proofs, Lean 4 formalization, computational verification,
> review and writing. It has not been peer-reviewed by human mathematicians, so read every
> paper-only proof and every citation with that in mind. The author takes responsibility for the
> results, citations and text.

## Abstract

Fix five outer unit normals in the plane and a positive vector $\gamma$ of cone volumes. How many
convex pentagons with those normals, and with the origin in their interior, have cone volumes
$\gamma$? Baumbach, Chen and Henk recently showed that generic fibers of this discrete
logarithmic Minkowski problem are finite and odd, and exhibited three pentagons with regular
normals and $\gamma = (4, 4, 1, 1, 4)$. We prove four results. For regular normals and every
positive reflection-symmetric target $(a, b, c, c, b)$, singular targets included, the fiber has
at most five elements. The target $(7, 4, 1, 1, 4)$ has exactly five, all nonsingular, with
Jacobian signs $(+, +, +, -, -)$. For the rational normals with half-angle tangents
$(0, 1/109, 56/85, -850/49, -33/16)$ and $\gamma = (9, 140, 88708, 11122, 21)$ there are seven
distinct nonsingular pentagons. For any five normals in general position, every fiber has at most
eleven elements, which proves the finiteness half of the Baumbach–Chen–Henk conjecture for five
normals in general position in the plane. Lean 4 checks the first three results; the eleven-point
bound is a paper proof. We also describe the exact chamber structure of the reflection-symmetric
slice for regular normals.

## 1. Introduction

Let $U = (u_1, \ldots, u_m)$ be unit vectors in $\mathbb{R}^n$ and $\gamma \in \mathbb{R}^m_{>0}$.
The discrete logarithmic Minkowski problem asks for polytopes $P$ with outer facet normals
$u_1, \ldots, u_m$ and with the origin in the interior, such that the cone over facet $i$ with apex
at the origin has volume $\gamma_i$. Writing $P = \{x : \langle x, u_i\rangle \le h_i\}$ with
support numbers $h \in \mathbb{R}^m_{>0}$, the cone-volume map sends $h$ to these cone volumes.
Its fiber $S(U, \gamma)$ is the set of solutions, and the image of the cone-volume map is the cone
$C_{\mathrm{cv}}(U)$. Under origin symmetry, the subspace concentration condition characterizes
existence (Böröczky, Lutwak, Yang and Zhang 2013). Without origin symmetry, subspace concentration
is sufficient for existence (Zhu 2014; Böröczky, Hegedűs and Zhu 2016; Chen, Li and Zhu 2019) but
not necessary: in general position every $\gamma \in \mathbb{R}^m_{>0}$ is realizable (Stancu 2002;
Zhu 2014), and indeed the target $(9, 140, 88708, 11122, 21)$ of Theorem 3 violates subspace
concentration since $\gamma_3 / \sum_i \gamma_i \approx 0.887 > 1/2$. For general non-symmetric
$U$, characterizing $C_{\mathrm{cv}}(U)$ is more delicate; see Baumbach (2026) in the plane and
Baumbach and Henk (2026) for polynomial inequalities on cone volumes. In the plane, for irreducible
origin-symmetric normals, a target realized by an origin-symmetric polygon has a unique
origin-symmetric realization (Stancu 2002; Böröczky, Lutwak, Yang and Zhang 2012; BCH Theorem A).
Both restrictions matter: for the square normals of Proposition 1, which are reducible, every
centered rectangle $[-w, w] \times [-1/w, 1/w]$ has four unit cone areas. Without symmetry the
solution need not be unique (Chen, Li and Zhu 2019). For the history and the wider family of
Minkowski problems see the survey of Huang, Yang and Zhang (2025).

Baumbach, Chen and Henk (2026, below BCH) study how large $S(U, \gamma)$ can be. Their
Conjecture 1.1 states that every fiber is finite if and only if $U$ is irreducible. They prove
finiteness for almost every $\gamma$ (Theorem 1.5), and their Thom–Milnor argument gives the
generic upper bound $n(2n - 1)^{m-1}$, which is $2 \cdot 3^4 = 162$ on the planar pentagon type
cone off $B(U)$; Theorem 4 below lowers this to the unconditional bound $11$ for five normals in
general position. BCH also recall the planar case $m = 4$, where Liu, Lu,
Sun and Xiong (2024) proved finiteness for irreducible $U$ and $|S| \in \{1, 2, 3\}$. For $U$ in general
position and $\gamma$ off a null set $B(U)$, BCH prove that $|S(U, \gamma)|$ is odd and that the
signs of the Jacobian determinants sum to $(-1)^{m+n-1}$ (Theorems 1.6 and 4.2). In the plane with
$m = 5$, two solutions were known from Chen, Li and Zhu (2019) and from an example of Malikiosis
recorded by Pollehn (2019). BCH Example 3.2 gives three for regular pentagon normals at
$\gamma = (4, 4, 1, 1, 4)$; BCH do not claim that three is maximal.

This paper treats $n = 2$, $m = 5$. Section 3 reduces the reflection-symmetric targets for regular
normals to one cubic and one quartic in a single ratio and proves that at most five solutions
exist (Theorem 1). Because the bound holds on $B(U)$ too, every fiber on that slice is finite
(Corollary 1). Section 4 shows that $(7, 4, 1, 1, 4)$ attains five (Theorem 2, Figure 1) and maps
the chambers of the slice (Figure 2). Section 5 gives seven nonsingular pentagons for explicit
rational normals (Theorem 3). Section 6 proves that for every five normals in general position
each fiber has at most eleven points (Theorem 4), by computing the degree of a finite projective
morphism, and deduces that the seven-point fiber of Theorem 3 is complete.

The scope is polygons with a fixed finite set of normals. For smooth planar bodies the picture is
different: Yagisita (2006) found two solutions, and Novaga and Stancu (2026) prove that
reflection-symmetric smooth solutions can be arbitrarily many. Stancu (2003) also studied solution
counts in the discrete plane; BCH point out that some of its general claims do not hold, and we do
not rely on it.

## 2. Setup

Order $u_1, \ldots, u_5$ counterclockwise, indices mod 5, and let $\theta_i \in (0, \pi)$ be the
turning angle from $u_i$ to $u_{i+1}$, with $s_i = \sin\theta_i = u_i \times u_{i+1}$, where
$x \times y = x_1y_2 - x_2y_1$. (If some turning angle is at least $\pi$, no bounded polygon has
these normals.) Consecutive support lines meet at the vertex $v_i$ shared by edges $i$ and $i+1$,
and the signed length of edge $i$ is linear in $h$:
$$\ell(h) = Lh, \qquad L_{i,i+1} = \frac{1}{s_i}, \quad L_{i,i-1} = \frac{1}{s_{i-1}}, \quad L_{ii} = -\frac{u_{i-1} \times u_{i+1}}{s_{i-1}s_i},$$
with all other entries zero. The cone-volume map is $F_i(h) = h_i (Lh)_i / 2$, and
$$S(U, \gamma) = \{h \in \mathbb{R}^5_{>0} : F(h) = \gamma\}.$$
For $\gamma > 0$, positive $h$ with $F(h) = \gamma$ has $Lh > 0$, so $\{x : \langle x, u_i\rangle \le h_i\}$
is a convex pentagon with five edges of positive length and the origin in its interior; $h$
determines the pentagon and conversely. The Jacobian is
$DF(h) = \tfrac12(\operatorname{diag}(h)L + \operatorname{diag}(Lh))$. For positive $\gamma$ every
solution lies in the open cone of full pentagons, so $\gamma \notin B(U)$ exactly when
$\det DF(h) \neq 0$ at every $h \in S(U, \gamma)$. We call such $\gamma$ nonsingular. Following
BCH, $U$ is in general position if no two normals are parallel, that is $u_i \times u_j \neq 0$
for $i \ne j$.

For regular normals $u_i = (\cos\tfrac{2\pi(i-1)}{5}, \sin\tfrac{2\pi(i-1)}{5})$ put
$$\kappa = 2\cos\tfrac{2\pi}{5} = \tfrac{\sqrt5 - 1}{2}, \qquad s = \sin\tfrac{2\pi}{5}, \qquad \kappa^2 = 1 - \kappa,$$
so $(Lh)_i = (h_{i-1} + h_{i+1} - \kappa h_i)/s$.

Regular triangles and squares frame the pentagon case.

**Proposition 1.** For regular triangle normals and every $\gamma \in \mathbb{R}^3_{>0}$ there is
exactly one positive solution, $h = \sqrt3\,\gamma / \sqrt{\sqrt3\,(\gamma_1 + \gamma_2 + \gamma_3)}$.
For square normals $(1,0), (0,1), (-1,0), (0,-1)$ and $\gamma \in \mathbb{R}^4_{>0}$ a positive
solution exists if and only if $\gamma_1 + \gamma_3 = \gamma_2 + \gamma_4$, and then there are
infinitely many.

*Proof.* For the triangle, $F_i(h) = h_i(h_1 + h_2 + h_3)/\sqrt3$, so $h$ is proportional to
$\gamma$ and the sum fixes the scale. For the square, $F_i(h) = h_i(h_{i-1} + h_{i+1})/2$, so
$\gamma_1 + \gamma_3 = (h_1 + h_3)(h_2 + h_4)/2 = \gamma_2 + \gamma_4$. Conversely, under that
balance, $h = (w\gamma_1/\sigma,\ 2\gamma_2/w,\ w\gamma_3/\sigma,\ 2\gamma_4/w)$ with
$\sigma = \gamma_1 + \gamma_3$ solves the system for every $w > 0$. $\square$

The square normals are reducible, so the continuum agrees with BCH Conjecture 1.1. Five is the
first number of regular normals with a finite fiber of more than one point.

## 3. Reflection-symmetric targets for regular normals

Let $\gamma = (a, b, c, c, b)$ with $a, b, c > 0$. This target is invariant under the reflection
that fixes $u_1$ and swaps $u_2 \leftrightarrow u_5$ and $u_3 \leftrightarrow u_4$. Set
$$M = r - 2\kappa,\qquad N = \kappa c r^2 + (b - c) r + b(1 - \kappa),$$
$$T = 2\kappa(r^2 - 2\kappa r + 1),\qquad U = (r - 1 - \kappa)(r^2 - 2\kappa r + 1),$$
$$P(r) = c^2 r^3 + (2\kappa b c - a c - (1 + \kappa)c^2)\,r^2 + \kappa b(2c - b)\,r + (1 - 2\kappa)\,b^2,$$
$$Q(r) = (b - \kappa c M)\,U - a M (r - \kappa), \qquad \pi(r) = bM - \kappa c r^2.$$

**Lemma 1.** Every $h \in S(U, \gamma)$ has the form
$h = \sqrt{2sq}\,(t,\ r + d,\ 1 + e,\ 1 - e,\ r - d)$ with $r = (h_2 + h_5)/(h_3 + h_4) > 0$,
$q, t > 0$ and $|e| < 1$, and exactly one of the following holds.

- *Symmetric branch:* $e = d = 0$, $P(r) = 0$, $q = c/(r + 1 - \kappa)$ and $t = N/(cr)$.
- *Asymmetric branch:* $e \ne 0$, $r > 1 + \kappa$, $Q(r) = 0$, $\pi(r) > 0$,
  $t = T/M$, $q = aM^2/(4\kappa^2(r + 1 - \kappa)U)$, $d = -Me$ and
  $e^2 = 1 - 4\kappa^2 c U/(aM^2)$.

Each root of $P$ therefore yields at most one solution, and each root of $Q$ at most two, which are
mirror images under the reflection.

*Proof.* Put $z = (h_3 + h_4)/2$ and $x = h/z = (t, r + d, 1 + e, 1 - e, r - d)$, with
$q = z^2/(2s)$. Then $\gamma_i = q\,x_i(x_{i-1} + x_{i+1} - \kappa x_i)$. Direct expansion gives
$$\frac{\gamma_3 - \gamma_4}{2q} = d + Me, \qquad \frac{\gamma_2 - \gamma_5}{2q} = d(t + 1 - 2\kappa r) + re.$$
Both vanish, so $d = -Me$ and, since $r - M(1 - 2\kappa r) = T$, also $e(T - Mt) = 0$. Using
$d = -Me$ and $e(T - Mt) = 0$, the remaining equations read
$$a = q\,t(2r - \kappa t), \qquad b = q\big(r(t + 1 - \kappa r) - \kappa M (r + 1 - \kappa)e^2\big), \qquad c = q(r + 1 - \kappa)(1 - e^2).$$
If $e = 0$, the last two give $q$ and $t$, and substituting into the first gives
$acr^2(r + 1 - \kappa) = N(2cr^2 - \kappa N)$. The identity
$N(2cr^2 - \kappa N) - acr^2(r + 1 - \kappa) = (r + 1 - \kappa)P(r)$, which uses
$\kappa^2 = 1 - \kappa$, yields $P(r) = 0$.

If $e \ne 0$, then $Mt = T > 0$, so $M > 0$ and $t = T/M$. The identities
$T(2rM - \kappa T) = 4\kappa^2(r + 1 - \kappa)U$ and $r(T + (1 - \kappa r)M) = \kappa r^2(r + 1 - \kappa)$
turn the equations for $a$ and $b$ into
$$aM^2 = 4\kappa^2 q (r + 1 - \kappa)U, \qquad bM = \kappa q (r + 1 - \kappa)(r^2 - M^2 e^2).$$
The first forces $U > 0$, hence $r > 1 + \kappa$. Combined with the equation for $c$ and
$r^2 - M^2 = 4\kappa(r - \kappa)$, the second gives
$\pi(r) = \kappa q(r + 1 - \kappa)(r^2 - M^2)e^2 > 0$ and
$(b - \kappa c M)M = 4\kappa^2 q (r + 1 - \kappa)(r - \kappa)$. Eliminating $q$ against the
equation for $a$ and dividing by $M > 0$ gives $Q(r) = 0$. The formulas for $q$ and $e^2$ follow.
Finally $e \mapsto -e$ swaps $h_2 \leftrightarrow h_5$ and $h_3 \leftrightarrow h_4$. $\square$

**Theorem 1.** For regular pentagon normals and all $a, b, c > 0$, the fiber
$S(U, (a, b, c, c, b))$ is finite and has at most five elements. This includes targets in
$B(U)$.

*Proof.* By Lemma 1 the fiber has at most $p + 2q$ elements, where $p$ counts positive roots of
$P$ and $q$ counts roots of $Q$ in $(1 + \kappa, \infty)$ with $\pi > 0$. Since $P$ is a cubic with
leading coefficient $c^2 > 0$, $p \le 3$, so the bound holds when $q = 0$.

Suppose $q \ge 1$, with an asymmetric root $r$. From $\pi(r) > 0$ and the identity
$\kappa r^2 - 8\kappa^2(r - 2\kappa) = \kappa(r - 4\kappa)^2 \ge 0$ we get
$b(r - 2\kappa) > \kappa c r^2 \ge 8\kappa^2 c (r - 2\kappa)$, so $b > 8\kappa^2 c > 3c$ because
$8\kappa^2 = 8 - 8\kappa > 3$. Now $P$ has at most one positive root. If $x \ne y$ were two,
$$x^2 P(y) - y^2 P(x) = (y - x)\big(c^2x^2y^2 + \kappa b(b - 2c)xy + (2\kappa - 1)b^2(x + y)\big) = 0,$$
and the bracket is positive because $b > 2c$ and $2\kappa > 1$. So $p \le 1$.

Next, $q \le 2$. Substitute $r = w + 1 + \kappa$ and $B = b - \kappa^3 c$. Then $Q$ becomes the
quartic in $w$ with coefficients, from $w^4$ down to $w^0$,
$$-\kappa c,\quad B - 2\kappa c,\quad 2B - c - a,\quad (1 + \kappa)B - (1 + \kappa^2)a,\quad -\kappa^2 a.$$
Admissible roots are positive in $w$. Suppose there were three distinct ones. The product of all
four roots is $\kappa a / c > 0$, so the fourth root is real and positive as well, and Vieta's
formulas force strict alternation of signs: $B > 2\kappa c$, $a > 2B - c$ and
$(1 + \kappa)B > (1 + \kappa^2)a$. But $a > 2B - c$ and $\kappa^2 = 1 - \kappa$ give
$(1 + \kappa)B - (1 + \kappa^2)a < (2 - \kappa)c - 3\kappa^2 B$, and $B > 2\kappa c$ with
$\kappa^3 = 2\kappa - 1$ makes this less than $(8 - 13\kappa)c < 0$, since $13\kappa > 8$. This
contradicts the third inequality. Hence $p + 2q \le 1 + 4 = 5$. $\square$

The proof needs no discriminant analysis. Because it bounds every fiber on the slice, not only
those off $B(U)$, it gives the following.

**Corollary 1.** BCH Conjecture 1.1 holds on the reflection-symmetric slice for regular pentagon
normals: every fiber $S(U, (a, b, c, c, b))$ with $a, b, c > 0$ is finite.

Theorem 4 below gives finiteness for every target and every general-position $U$, by a
different and non-elementary argument with a weaker bound.

## 4. Five pentagons at $(7, 4, 1, 1, 4)$

**Theorem 2.** For regular pentagon normals, $S(U, (7, 4, 1, 1, 4))$ has exactly five elements.
All five are nonsingular. The Jacobian determinant is positive at the symmetric solution and at
the mirror pair from the asymmetric root $r_1 \approx 3.906955$, and negative at the mirror pair
from $r_2 \approx 4.705502$. Hence $(7, 4, 1, 1, 4) \notin B(U)$, and the signs sum to
$+1 = (-1)^{5 + 2 - 1}$, as BCH Theorem 4.2 requires.

*Proof sketch.* At $(a, b, c) = (7, 4, 1)$,
$P(r) = r^3 + (7\kappa - 8)r^2 - 8\kappa r + 16 - 32\kappa$. Exact sign evaluations at rational
points over $\mathbb{Q}(\sqrt5)$ give a root of $P$ in $(4.85, 4.86)$ and roots of $Q$ in
$(3.9, 4)$ and $(4.7, 4.71)$, with $\pi > 0$ at both quartic roots. Lemma 1's construction turns
these roots into five positive solutions with positive edges, pairwise distinct because their
ratios $r$ differ or their values of $e$ have opposite signs. Since an asymmetric root exists, the
proof of Theorem 1 caps the count at five. Rational interval bounds on the $5 \times 5$
determinants give the signs. $\square$

Table 1 lists the solutions. All edge lengths exceed 1.8, the two mirror pairs differ from the
symmetric pentagon by visible amounts (Figure 1), and all five have total area 17.

Table 1. The five solutions for regular normals and $\gamma = (7, 4, 1, 1, 4)$, rounded to four places.

| branch | root $r$ | support numbers $h$ | $\operatorname{sgn}\det DF$ |
|:---|---:|:---|:---:|
| asymmetric | 3.9070 | (3.9382, 2.0204, 1.0763, 0.4121, 3.7945) | $+$ |
| asymmetric | 3.9070 | (3.9382, 3.7945, 0.4121, 1.0763, 2.0204) | $+$ |
| asymmetric | 4.7055 | (3.8323, 2.5481, 0.7285, 0.5133, 3.2947) | $-$ |
| asymmetric | 4.7055 | (3.8323, 3.2947, 0.5133, 0.7285, 2.5481) | $-$ |
| symmetric | 4.8530 | (3.8061, 2.9253, 0.6028, 0.6028, 2.9253) | $+$ |

![The five pentagons with regular normals and cone volumes $(7, 4, 1, 1, 4)$, drawn at one scale and orientation. Each wedge joins the origin (dot) to one edge; its area is the cone volume of that edge. The middle pentagon is reflection-symmetric; the outer pairs are mirror images.](figures/fig1_five_pentagons.svg)

**Remark 1.** Among positive integer triples $(a, b, c)$, the target $(7, 4, 1, 1, 4)$ is the only
one with five distinct solutions and total area $a + 2b + 2c \le 17$, and also the only one with
five distinct solutions and $\max(a, b, c) \le 7$. The proof uses $b > 3c$ from Theorem 1 and
three explicit bounds of the form $a > K c$ along the upper pitchfork described below. This is a
minimality statement about one witness, not a structural result.

**The chamber structure of the slice.** The map $h \mapsto F(h)$ is homogeneous of degree two, so
$S(U, \lambda\gamma) = \sqrt\lambda\, S(U, \gamma)$ and the count depends only on $(a/c, b/c)$.
Take $c = 1$. By Lemma 1, every positive root of $P$ gives a valid symmetric pentagon (the identity
$N(2r^2 - \kappa N) = ar^2(r + 1 - \kappa) > 0$ forces $N > 0$, hence $t > 0$). For any root of
$Q$ in $(1 + \kappa, \infty)$ with $\pi(r) > 0$, the equation $Q(r) = 0$ gives
$aM^2 - 4\kappa^2 U = U\pi(r)/(r - \kappa) > 0$, so $e^2 > 0$ in Lemma 1. Since
$M = r - 2\kappa > 0$ and $U > 0$, the formulas give $q, t > 0$ and $|e| < 1$, hence
$r > M|e|$. Substituting either sign of $e$ into those formulas gives the prescribed cone volumes
and positive supports, so each such root gives two valid asymmetric pentagons. Fixing $b > 0$
and varying $a > 0$ counts both branches on each horizontal line.

- *Symmetric branch and fold:* $P(r) = r^2(\sigma_b(r) - a)$ with
  $\sigma_b(r) = r + 2\kappa b - 1 - \kappa + \kappa b(2 - b)/r + (1 - 2\kappa)b^2/r^2$, which
  tends to $-\infty$ as $r \to 0^+$ and to $+\infty$ as $r \to \infty$. Its derivative is
  $\sigma_b'(r) = g_b(r)/r^3$ with $g_b(r) = r^3 - \kappa b(2 - b)r + 2(2\kappa - 1)b^2$. For
  $b \ge 2$ we have $g_b > 0$ on $(0, \infty)$. For $0 < b < 2$, $g_b$ attains its unique positive
  minimum at $r_0 = \sqrt{\kappa b(2 - b)/3}$, where $g_b(r_0) < 0$ if and only if
  $\kappa^3(2 - b)^3 > 27(2\kappa - 1)^2 b$. This holds on $(0, b_c)$, where $b_c \approx 0.514402$
  is the unique root in $(0, 2)$ of $\kappa^3(2 - b)^3 = 27(2\kappa - 1)^2 b$. Hence for
  $b \ge b_c$, $\sigma_b$ is strictly increasing and $P$ has one positive root for every $a > 0$.
  For $0 < b < b_c$, $g_b$ has two positive roots $r_- < r_0 < r_+$, so $\sigma_b$ has a local
  maximum $a_{\max}(b) = \sigma_b(r_-)$ and a local minimum $a_{\min}(b) = \sigma_b(r_+)$, meeting
  at the cusp $(a, b) \approx (0.208136, b_c)$. At $a = 0$,
  $P(r) = (r - \kappa^2 b)(r^2 - (1 + \kappa)(1 - b)r + \kappa b)$. For
  $b < b_c < 2/(3\kappa^3 + 1) \approx 1.17$, we have $3\kappa^3 b < 2 - b$, so $\kappa^2 b < r_0$.
  Since $g_b(\kappa^2 b) = 2(2 - 3\kappa)b^3 > 0$, it follows that $\kappa^2 b < r_-$ and
  $a_{\max}(b) > \sigma_b(\kappa^2 b) = 0$. The quadratic factor has two positive roots
  for $b < b_z$, a double root at $b = b_z$, and none for $b > b_z$, where $b_z \approx 0.391773$ is
  the root in $(0, 1)$ of $(1 - b)^2 = 4\kappa^3 b$. Thus $a_{\min}(b) \le 0$ on $(0, b_z]$ and
  $a_{\min}(b) > 0$ on $(b_z, b_c)$. For positive targets $a > 0$, the symmetric branch therefore
  gives three solutions when $\max(0, a_{\min}(b)) < a < a_{\max}(b)$ (bounded below by $a = 0$ on
  $(0, b_z]$ and by the lower fold arc on $(b_z, b_c)$) and one outside the closed chamber.
- *Pitchfork:* $\pi(r) = 0$ at a root of $Q$, where a mirror pair merges into a symmetric solution.
  For $r > 1 + \kappa$, $\pi(r) > 0$ is equivalent to $b > b_{\mathrm{pitch}}(r) = \kappa r^2/M$,
  along which both branches give $a = a_{\mathrm{pitch}}(r) = 4\kappa^2 U/M^2$. Because
  $b_{\mathrm{pitch}}'(r) = \kappa r(r - 4\kappa)/M^2$, $b_{\mathrm{pitch}}$ decreases from
  $(1 + \kappa)^2/\kappa = 2 + \sqrt5$ at $r = 1 + \kappa$ to its minimum
  $8\kappa^2 \approx 3.055728$ at $r = 4\kappa$ and then increases to $+\infty$; meanwhile
  $a_{\mathrm{pitch}}'(r) > 0$ for all $r > 1 + \kappa$. Thus no asymmetric solutions exist for
  $b \le 8\kappa^2$. For $b > 8\kappa^2$, the admissible interval
  $I_b = \{r > 1 + \kappa : \pi(r) > 0\}$ is $(r_{\mathrm{lo}}(b), r_{\mathrm{hi}}(b))$, where
  $r_{\mathrm{hi}}(b) > 4\kappa$ solves $b_{\mathrm{pitch}}(r) = b$, and $r_{\mathrm{lo}}(b)$ is
  the smaller root of $b_{\mathrm{pitch}}(r) = b$ for $8\kappa^2 < b < 2 + \sqrt5$ and $1 + \kappa$
  for $b \ge 2 + \sqrt5$ (so the lower pitchfork reaches $a = 0$ at $b = 2 + \sqrt5$).
- *Asymmetric branch and fold:* at $c = 1$, $Q(r) = V(r)(A_b(r) - a)$ with $V = M(r - \kappa) > 0$
  and $A_b(r) = U(b - \kappa M)/V$. Differentiating gives
  $$A_b'(r) = \frac{H(r)\big(b - J(r)/H(r)\big)}{V(r)^2}, \qquad H = U'V - UV',\quad J = \kappa(MH + UV).$$
  On $r > 1 + \kappa$, $H(r) > 0$ and $b_{\mathrm{fold}}(r) = J(r)/H(r)$ is strictly increasing
  (since $J'H - JH' > 0$). Along the double-root curve $(a_{\mathrm{fold}}, b_{\mathrm{fold}})$
  with $a_{\mathrm{fold}} = U(b_{\mathrm{fold}} - \kappa M)/V$, we have $\pi = E/H$ with
  $E = MJ - \kappa r^2 H$. On $r > 1 + \kappa$, $E$ has a single root $r_* \in (4\kappa, 4)$,
  $r_* \approx 3.945100$, so $b_{\mathrm{fold}} < b_{\mathrm{pitch}}$ on $(1 + \kappa, r_*)$ and
  $b_{\mathrm{fold}} > b_{\mathrm{pitch}}$ on $(r_*, \infty)$. The double root is inadmissible below
  $r_*$ (for instance, at $r = 2$ we have $(a, b) \approx (0.336698, 0.840277)$ and
  $\pi \approx -1.830221$). The fold meets the upper pitchfork at
  $(a_*, b_*) = (4\kappa^2 U/M^2, \kappa r^2/M)|_{r = r_*} \approx (5.662173, 3.550702)$, where
  $a_{\mathrm{fold}}' b_{\mathrm{pitch}}' - a_{\mathrm{pitch}}' b_{\mathrm{fold}}' \equiv 0 \pmod{E(r)}$
  gives tangency.

This determines the asymmetric count on every horizontal line $b > 8\kappa^2$. Set
$a_{\mathrm{lo}}(b) = A_b(r_{\mathrm{lo}}(b))$ (equal to $a_{\mathrm{pitch}}(r_{\mathrm{lo}})$ for
$b < 2 + \sqrt5$ and $0$ for $b \ge 2 + \sqrt5$) and
$a_{\mathrm{hi}}(b) = a_{\mathrm{pitch}}(r_{\mathrm{hi}}(b)) > a_{\mathrm{lo}}(b)$. For
$8\kappa^2 < b \le b_*$, every $r \in I_b$ satisfies $r < r_{\mathrm{hi}}(b) \le r_*$, so
$b_{\mathrm{fold}}(r) < b_{\mathrm{pitch}}(r) < b$ and $A_b' > 0$ on $I_b$; hence $A_b$ rises
strictly from $a_{\mathrm{lo}}(b)$ to $a_{\mathrm{hi}}(b)$, giving one admissible root of $Q$ (two
asymmetric pentagons) for $a_{\mathrm{lo}}(b) < a < a_{\mathrm{hi}}(b)$ and none outside. For
$b > b_*$, $b_{\mathrm{fold}}(r_{\mathrm{lo}}) < b$ by the lower pitchfork inequality or by
$b_{\mathrm{fold}}(1 + \kappa) = \kappa^3 < b$ when $b \ge 2 + \sqrt5$. Since $r_{\mathrm{hi}} > r_*$,
we also have $b < b_{\mathrm{fold}}(r_{\mathrm{hi}})$. Strict monotonicity of $b_{\mathrm{fold}}$
gives a unique critical point
$r_{\mathrm{fold}}(b) \in (r_*, r_{\mathrm{hi}}(b)) \subset I_b$ where $A_b$ attains its maximum
$a_{\mathrm{fold}}(b) > a_{\mathrm{hi}}(b)$. Thus $A_b(r) = a$ has one root in $I_b$ for
$a_{\mathrm{lo}}(b) < a \le a_{\mathrm{hi}}(b)$, two roots (four asymmetric pentagons) for
$a_{\mathrm{hi}}(b) < a < a_{\mathrm{fold}}(b)$, one double root (two singular asymmetric
pentagons) at $a = a_{\mathrm{fold}}(b)$, and none for $a \le a_{\mathrm{lo}}(b)$ or
$a > a_{\mathrm{fold}}(b)$. At the double root, differentiating $F(h(r)) = (A_b(r), b, 1, 1, b)$
gives $DF(h(r))h'(r) = 0$ with $h'(r) \ne 0$ because the support ratio of $h(r)$ is $r$.

Combining both branches (noting $b_c < 8\kappa^2$) proves the chamber counts of Figure 2: one
solution outside the chambers, three inside the symmetric fold and between the pitchfork arcs (with
lower boundary $a = 0$ on $b \le b_z$ and on $b \ge 2 + \sqrt5$), and five in the wedge between the
upper pitchfork and the asymmetric fold for $b > b_*$. At $b = 4$ the boundaries are
$a \approx 0.653768$, $6.942979$ and $7.098290$. BCH's $(4, 4, 1, 1, 4)$ lies in a three-solution
chamber, and $a = 7$ lies in the five-solution window $(6.942979, 7.098290)$. On the curves the
fiber is singular. For example, at $(a, b) = (2 - 3\kappa, 2\kappa^3)$ the cubic factors as
$(r - 2\kappa^3)^2(r - \kappa^3)$, both roots give positive pentagons, and $b < 3c$ rules out
asymmetric solutions, so the fiber has exactly two elements. Even fibers like this one lie in
$B(U)$.

![Fiber sizes for regular normals and targets $(a, b, c, c, b)$, in units with $c = 1$. Left: the three-solution chamber of the symmetric cubic, bounded by its fold. Right: the three-solution chamber between the pitchfork arcs, and the five-solution chamber (orange) between the upper pitchfork and the asymmetric fold. Dots mark BCH Example 3.2, $(a, b) = (4, 4)$, and Theorem 2, $(a, b) = (7, 4)$.](figures/fig2_phase_diagram.svg)

The identities and sign facts used in this horizontal-line proof ($H > 0$, $J'H - JH' > 0$, the
unique root $r_*$ of $E$, $a_{\mathrm{pitch}}' > 0$, the tangency modulo $E(r)$, the $a = 0$
factorization of $P$, and the brackets for $r_*$, $b_c$ and $b_z$) are exact over
$\mathbb{Q}(\sqrt5)$ and checked symbolically in the accompanying verifier, which also
cross-checks the chamber counts numerically at 4,500 sampled targets. None of this chamber analysis
or Figure 2 is formalized in Lean; Theorems 1 and 2 do not depend on it.

## 5. Seven pentagons for rational normals

Let $u(t) = \big((1 - t^2)/(1 + t^2),\ 2t/(1 + t^2)\big)$, the unit vector with half-angle
tangent $t$, and take
$$U = \big(u(0),\ u(\tfrac{1}{109}),\ u(\tfrac{56}{85}),\ u(-\tfrac{850}{49}),\ u(-\tfrac{33}{16})\big),$$
that is,
$$(1, 0),\ \big(\tfrac{5940}{5941}, \tfrac{109}{5941}\big),\ \big(\tfrac{4089}{10361}, \tfrac{9520}{10361}\big),\ \big(-\tfrac{720099}{724901}, -\tfrac{83300}{724901}\big),\ \big(-\tfrac{833}{1345}, -\tfrac{1056}{1345}\big),$$
at angles about $0^\circ, 1.05^\circ, 66.76^\circ, 186.60^\circ, 231.73^\circ$. These are unit vectors
in counterclockwise order with positive consecutive cross products, and no two are parallel, so
$U$ is in general position. The normals and target were found by a numerical search over angles
and cone volumes; the certificate below does not depend on the search.

**Theorem 3.** For these normals and $\gamma = (9, 140, 88708, 11122, 21)$, there are seven
pairwise distinct support vectors $h^{(1)}, \ldots, h^{(7)} \in S(U, \gamma)$. Each is a strictly
convex pentagon: positive supports, five positive edges, and each vertex strictly inside the three
half-planes not defining it. At each, $F$ is differentiable with derivative $DF(h^{(k)})$ and
$\det DF(h^{(k)}) \ne 0$. Four determinants are positive and three are negative.

*Proof sketch.* Work at the scaled target $\gamma' = \gamma/200000$; rescaling by $\sqrt{200000}$
recovers $\gamma$ and multiplies every determinant by $200000^{5/2} > 0$. For each $k$ fix a
rational center $c_k$ with denominator $10^{13}$ and a rational matrix $A_k$ with denominator
$100$ approximating $DF(c_k)^{-1}$, and let $B_k$ be the closed $\ell^\infty$ box of radius
$\rho = 10^{-9}$ around $c_k$. Because $F$ is quadratic,
$$F(x) - F(y) = DF\big(\tfrac{x + y}{2}\big)(x - y)$$
exactly. Hence $T_k(h) = h - A_k(F(h) - \gamma')$ satisfies
$\lVert T_k(x) - T_k(y)\rVert_\infty \le \tfrac12 \lVert x - y\rVert_\infty$ on $B_k$ as soon as, row by row,
$\sum_j |(I - A_k DF(c_k))_{ij}| + \rho\,\lambda \sum_j |(A_k)_{ij}| \le \tfrac12$, where
$\lambda = 111$ bounds the absolute row sums of $L$. Together with the residual bound
$|A_k(F(c_k) - \gamma')|_i \le \rho/2$, $T_k$ maps $B_k$ into itself, so it has a unique fixed
point, which is a zero of $F - \gamma'$. Both inequalities are exact rational computations. The
same row bound makes $I - t(I - A_k DF(h))$ nonsingular for $t \in [0, 1]$, so
$\det A_k \det DF(h) > 0$ and the sign of $\det DF$ is that of the rational number $\det A_k$.
Margins checked at $c_k$ that exceed the box radius times the relevant row sums give positive
supports, positive edges and strict slack at every vertex. The first coordinates of the centers
differ by more than $2\rho$, so the seven solutions are distinct. $\square$

Table 2. The seven solutions of Theorem 3 at the integer target, rounded.

| $h_1$ | $h_2$ | $h_3$ | $h_4$ | $h_5$ | $\operatorname{sgn}\det DF$ |
|---:|---:|---:|---:|---:|:---:|
| 0.016 | 20.493 | 1037.943 | 18.676 | 1.613 | $-$ |
| 0.131 | 0.226 | 1133.296 | 15.376 | 103.905 | $-$ |
| 0.635 | 1.145 | 248.767 | 591.136 | 0.050 | $+$ |
| 2.929 | 0.201 | 1134.505 | 15.127 | 119.719 | $+$ |
| 0.093 | 3.658 | 248.355 | 589.812 | 0.050 | $+$ |
| 0.014 | 20.662 | 1046.426 | 16.413 | 110.389 | $+$ |
| 0.380 | 1.242 | 248.750 | 591.085 | 0.050 | $-$ |

The signs sum to $+1$, as BCH Theorem 4.2 predicts for a nonsingular target. The normals $u_1$
and $u_2$ differ by about one degree and the areas span four orders of magnitude, so the pentagons
are long slivers that are hard to tell apart in a drawing at equal scale.

## 6. At most eleven pentagons for five normals in general position

This section is a paper proof. It is not formalized, and we have not found the argument in the
literature.

We say $U$ *positively spans* the plane if, in counterclockwise order, every turning angle
$\theta_i$ lies in $(0, \pi)$. This is exactly when bounded pentagons with normals $U$ exist, and
BCH impose it throughout.

**Lemma 2.** Let $U$ be five unit vectors in general position that positively span the plane.
Then $\ker L = \{(\langle p, u_i\rangle)_i : p \in \mathbb{R}^2\}$ has dimension 2, $L$ has rank
3, and the principal minors of $L$ satisfy:

1. $L_{ii} = -(u_{i-1} \times u_{i+1})/(s_{i-1}s_i) \ne 0$;
2. $\det L_{\{i, i+1\}} = (u_{i-1} \times u_{i+2})/(s_{i-1}s_is_{i+1}) \ne 0$, and the minors on
   nonadjacent pairs are products of two nonzero diagonal entries;
3. for $|I| = 3$ with complement $\{j, k\}$, $\det L_{II} = \mu\,(u_j \times u_k)^2$ for one
   constant $\mu \ne 0$, so every $3 \times 3$ principal minor is nonzero.

*Proof.* Translating the pentagon by $p$ changes $h$ by $(\langle p, u_i\rangle)_i$ and leaves the
edges unchanged, so these vectors lie in $\ker L$. They form a plane, because $u_1$ and $u_2$ are
linearly independent. Conversely, row $i$ of $Lx = 0$ reads
$x_{i-1}/s_{i-1} + L_{ii}x_i + x_{i+1}/s_i = 0$, and $s_i \ne 0$, so $x_{i+1}$ is determined by
$x_{i-1}$ and $x_i$. By this recurrence two consecutive coordinates determine every solution of
$Lx = 0$, so $\dim\ker L \le 2$. Hence the kernel is exactly the translation plane and $L$ has
rank 3. Part 1 is the definition and general position. With
$L_{ii} = -(\cot\theta_{i-1} + \cot\theta_i)$, $L_{i,i+1} = \csc\theta_i$ and
$\alpha, \beta, \delta = \theta_{i-1}, \theta_i, \theta_{i+1}$,
$$\det L_{\{i,i+1\}} = \cot\alpha\cot\beta + \cot\beta\cot\delta + \cot\delta\cot\alpha - 1 = \frac{\sin(\alpha + \beta + \delta)}{\sin\alpha\sin\beta\sin\delta},$$
and $\sin(\alpha + \beta + \delta) = u_{i-1} \times u_{i+2}$. For part 3, $L$ is symmetric of rank 3,
as just shown,
so $L = W D W^{\mathsf T}$ with $W$ a $5 \times 3$ basis of $\operatorname{im} L = (\ker L)^\perp$ and
$\det D \ne 0$. By Cauchy–Binet, $\det L_{II} = \det D\,(\det W_I)^2$. The $3 \times 3$ minors of
$W$ are the Plücker coordinates of $(\ker L)^\perp$, which agree up to sign and one common factor
with the complementary $2 \times 2$ minors of the kernel basis $(u_i^{\mathsf T})_i$, namely
$\pm\, u_j \times u_k$. $\square$

**Theorem 4.** Let $U$ be five unit vectors in $\mathbb{R}^2$ in general position that positively
span the plane. For every $\gamma \in \mathbb{R}^5_{>0}$, $|S(U, \gamma)| \le 11$. Every complex
solution of $F(h) = \gamma$ is isolated, and the solutions come in pairs $\pm h$ forming exactly
11 pairs when counted with multiplicity.

If $U$ is in general position but does not positively span the plane, no pentagon has normals $U$,
so $S(U, \gamma)$ is empty; Theorem 4 makes no claim about complex solutions in that case.

*Proof.* By Lemma 2, $L$ has rank 3 and the stated principal minors. Let
$X \subset \mathbb{P}^4 \times \mathbb{P}(\operatorname{im} L)$ be the set of pairs $([x], [y])$
with $Lx \in \mathbb{C}y$, where $\mathbb{P}(\operatorname{im} L) \cong \mathbb{P}^2$. Over each
$[y]$ the fiber is $\mathbb{P}(L^{-1}(\mathbb{C}y)) \cong \mathbb{P}^2$, so $X$ is a
$\mathbb{P}^2$-bundle over $\mathbb{P}^2$: smooth, irreducible, of dimension 4. It is the zero
locus of the section of $\mathcal{Q} \otimes \mathcal{O}(1, 0)$ induced by $Lx$, where
$\mathcal{Q}$ is the rank-2 universal quotient bundle on $\mathbb{P}^2$, so its class is
$H^2 + HJ + J^2$, with $H, J$ the hyperplane classes of the two factors.

Define $\varphi : X \to \mathbb{P}^4$ by $\varphi([x], [y]) = [x_1y_1 : \cdots : x_5y_5]$. It has
no base points. If $Lx \ne 0$, then $y \in \mathbb{C}Lx$; let $I$ be the support of $x$. If all
$x_iy_i$ vanished, then $L_{II}x_I = 0$. For $|I| \le 3$ this contradicts Lemma 2. For $|I| = 4$,
$L_{II}$ has rank 3 and its kernel contains the restriction of the kernel vector of $L$ that
vanishes at the missing index, so $x \in \ker L$, a contradiction; $|I| = 5$ is the same. If
$Lx = 0$, then $x_i = \langle p, u_i\rangle$ with $p \ne 0$ vanishes at most at one index $j$
(general position), and $y \in (\ker L)^\perp$ is not a multiple of $e_j$, since
$\langle e_j, \ker L\rangle \ne 0$. So some $x_iy_i \ne 0$.

Then $\varphi^*\mathcal{O}(1) = \mathcal{O}(1, 1)|_X$ is ample, so $\varphi$ contracts no curve and
is finite, hence surjective. Its degree is
$$\int_X (H + J)^4 = \int_{\mathbb{P}^4 \times \mathbb{P}^2} (H^2 + HJ + J^2)(H + J)^4 = 6 + 4 + 1 = 11,$$
using $H^5 = J^3 = 0$ and $\int H^4J^2 = 1$. A finite surjective morphism from a variety onto the
normal variety $\mathbb{P}^4$ has at most $\deg\varphi$ points in each fiber; since $X$ and
$\mathbb{P}^4$ are smooth, $\varphi$ is also flat, so every fiber has length exactly 11.

For $\gamma > 0$ the fiber over $[\gamma]$ avoids $Lx = 0$, because there
$\sum_i x_iy_i = \langle x, y\rangle = 0$ while $\sum\gamma_i > 0$. On the open locus
$\{Lx \ne 0\} \subset X$, the first projection to
$\mathbb{P}^4 \setminus \mathbb{P}(\ker L)$ is a scheme isomorphism with inverse
$[x] \mapsto ([x], [Lx])$. Since $\gamma_1 > 0$, every point of the fiber has $x_1 \ne 0$ and
$F_1(x) \ne 0$; on the affine chart $x_1 = 1$, lifting $[x]$ to $h = tx$ with $F(h) = \gamma$
adjoins $t$ with $t^2 = \gamma_1 / F_1(x)$, making both $t$ and $2t$ units in the local ring. The
affine fiber $\{F(h) = \gamma\}$ is therefore an étale $2{:}1$ cover of the projective fiber
$\varphi^{-1}([\gamma])$, so projective fiber length $11$ transfers directly to the affine
intersection multiplicity of the $11$ pairs $\pm h$, including at singular points. Finally,
$h \mapsto ([h], [Lh])$ embeds $S(U, \gamma)$ into the fiber: if $[h] = [h']$ with $h, h' > 0$,
then $h' = \lambda h$ with $\lambda > 0$ and $F(h') = \lambda^2 F(h)$ forces $\lambda = 1$. $\square$

**Corollary 2.** For five normals in general position in the plane, every fiber of the cone-volume
map is finite: by Theorem 4 if $U$ positively spans the plane, and because the fiber is empty
otherwise. This gives a self-contained proof of the finiteness direction of BCH Conjecture 1.1 for
$n = 2$, $m = 5$ and $U$ in general position, together with the explicit uniform bound
$|S(U, \gamma)| \le 11$.

Any five distinct planar normals are irreducible, so the configurations outside general position
have one or two opposite pairs (for example, turning angles $90^\circ, 90^\circ, 90^\circ, 45^\circ,
45^\circ$). For positively spanning normals, if $u_a = -u_{a+2}$, then $L_{a+1,a+1} = 0$ and
$\det L_{\{a+3,a+4\}} = 0$, so the base locus of $\varphi$ contains a line and the proof of
Theorem 4 does not apply as written. An online note by Schubr (December 2026) announces finiteness
for all irreducible planar configurations.

**Corollary 3.** The fiber in Theorem 3 has exactly seven elements.

*Proof.* Beyond the seven real boxes of Theorem 3, the same rational Newton–Kantorovich test, run
over the Gaussian rationals with $|x + iy| = |x| + |y|$, isolates four nonreal solutions. The 22
boxes around $\pm$ each of the eleven centers are pairwise disjoint (each center is also more than
$2\rho$ from its own negative) and each contains exactly one
simple root, so they account for all 11 pairs of Theorem 4, and no other positive solution
exists. $\square$

Corollary 3 relies on Theorem 4 and on exact rational computations in the accompanying verifier,
not on Lean. For regular normals, Theorem 4 gives at most 11 solutions for every positive target,
not only reflection-symmetric ones.

## 7. Open questions

1. *Regular normals, all targets.* Is $\max_\gamma |S(U_{\text{reg}}, \gamma)| = 5$? Theorem 1
   proves this on the reflection slice and Theorem 4 gives 11 in general. A numerical homotopy
   continuation (`homotopy.py`, seed 261021533) started from the 22 affine solutions at
   $(7, 4, 1, 1, 4)$ and tracked them along a randomly bent complex arc to 4,000 broad targets
   and to 4,000 perturbations of $(7, 4, 1, 1, 4)$ and of the broad targets with five solutions. No target was exactly
   reflection-symmetric, and every target gave 22 distinct endpoints. It found only 1, 3 and 5
   solutions (3,740, 2,068 and 2,192 times). The focused targets over-represent the
   five-solution chamber, so these frequencies describe the search, not the target space.
2. *Arbitrary normals.* Let $M_5$ be the largest $|S(U, \gamma)|$ over five planar normals in
   general position and positive $\gamma$. Theorems 3 and 4 give $7 \le M_5 \le 11$, and a value
   above 7 would have to be odd for nonsingular targets. Can all 11 branches be real and
   positive?
3. *More normals.* The construction of Theorem 4 makes sense for every $m$, with degree
   $\sum_{j=0}^{m-3}\binom{m-1}{j}$, which is 1 for triangles and 4 for quadrilaterals, against the
   sharp value 3 of Liu, Lu, Sun and Xiong. Base-point freeness then needs principal-minor
   conditions that we have checked only for $m = 5$.

## Formal verification and code availability

Lean 4 with Mathlib checks Proposition 1, Theorems 1–3 and Remark 1, with the standard axioms and
no `sorry`, in the modules `Minimal/Geometry/PentagonConeVolume.lean` and
`Minimal/Geometry/SevenPentagons.lean`; the repository README lists the declarations. Lemma 2,
Theorem 4, Corollaries 2 and 3, the chamber structure of Section 4 and the numerical evidence in
Section 7 are not formalized. Lean defines `coneVolume_reg3` and `coneVolume_reg4` by their closed
forms, states the triangle result as existence and uniqueness, and certifies the Jacobian sign
counts for the five- and seven-solution theorems in aggregate, while `check.py` verifies the
single counterclockwise turn of the rational normals described in the module documentation.

The verifier `check.py`, in the paper's directory `papers`,
recomputes the regular fibers in floating point, checks the chamber-curve identities and sign facts of Section 4 exactly over
$\mathbb{Q}(\sqrt5)$, repeats the seven real and four complex box certificates and the rank
conditions in exact rational arithmetic, and spot-checks the minor identities of Lemma 2.
`homotopy.py` reproduces the continuation run of Section 7, and `build.py` regenerates both
figures.

## References

- Tom Baumbach, *On the discrete logarithmic Minkowski problem in the plane*, arXiv:2601.13159
  (2026). <https://arxiv.org/abs/2601.13159>
- Tom Baumbach, Zhang Chen and Martin Henk, *On the solution sets of the cone-volume map*,
  arXiv:2610.21533 (2026). <https://arxiv.org/abs/2610.21533>
- Tom Baumbach and Martin Henk, *On polynomial inequalities for cone-volumes of polytopes*,
  Canad. Math. Bull., published online (2026). <https://doi.org/10.4153/S0008439526102902>
- Károly J. Böröczky, Pál Hegedűs and Guangxian Zhu, *On the discrete logarithmic Minkowski
  problem*, Int. Math. Res. Not. IMRN 2016(6), 1807–1838 (2016).
  <https://doi.org/10.1093/imrn/rnv189>
- Károly J. Böröczky, Erwin Lutwak, Deane Yang and Gaoyong Zhang, *The log-Brunn–Minkowski
  inequality*, Adv. Math. 231(3–4), 1974–1997 (2012). <https://doi.org/10.1016/j.aim.2012.07.015>
- Károly J. Böröczky, Erwin Lutwak, Deane Yang and Gaoyong Zhang, *The logarithmic Minkowski
  problem*, J. Amer. Math. Soc. 26(3), 831–852 (2013).
  <https://doi.org/10.1090/S0894-0347-2012-00741-3>
- Shibing Chen, Qi-Rui Li and Guangxian Zhu, *The logarithmic Minkowski problem for non-symmetric
  measures*, Trans. Amer. Math. Soc. 371(4), 2623–2641 (2019). <https://doi.org/10.1090/tran/7499>
- Yong Huang, Deane Yang and Gaoyong Zhang, *Minkowski problems for geometric measures*, Bull.
  Amer. Math. Soc. 62(3), 359–425 (2025). <https://doi.org/10.1090/bull/1858>
- Yude Liu, Xinbao Lu, Qiang Sun and Ge Xiong, *The logarithmic Minkowski problem in
  $\mathbb{R}^2$*, Pure Appl. Math. Q. 20(2), 869–902 (2024).
  <https://doi.org/10.4310/PAMQ.2024.v20.n2.a5>
- Matteo Novaga and Alina Stancu, *High multiplicity for the planar logarithmic Minkowski
  problem*, arXiv:2612.07474 (2026). <https://arxiv.org/abs/2612.07474>
- Hannes Pollehn, *Subspace concentration of geometric measures*, PhD thesis, Technische
  Universität Berlin (2019). <https://doi.org/10.14279/depositonce-8210>
- Scott Schubr, *Finite fibers of the planar cone-volume map*, online note, Luminary Research Archive
  (December 3, 2026). <https://research.luminaryoddities.org/all-research?edition=1&paper=finite-fibers-planar-cone-volume-map>
- Alina Stancu, *The discrete planar $L_0$-Minkowski problem*, Adv. Math. 167(1), 160–174 (2002).
  <https://doi.org/10.1006/aima.2001.2040>
- Alina Stancu, *On the number of solutions to the discrete two-dimensional $L_0$-Minkowski
  problem*, Adv. Math. 180(1), 290–323 (2003). <https://doi.org/10.1016/S0001-8708(03)00005-7>
- Hiroki Yagisita, *Non-uniqueness of self-similar shrinking curves for an anisotropic curvature
  flow*, Calc. Var. Partial Differential Equations 26(1), 49–55 (2006).
  <https://doi.org/10.1007/s00526-005-0357-2>
- Guangxian Zhu, *The logarithmic Minkowski problem for polytopes*, Adv. Math. 262, 909–931
  (2014). <https://doi.org/10.1016/j.aim.2014.06.004>
