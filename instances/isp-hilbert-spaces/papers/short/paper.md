<!-- passage:front -->
<header class="front">
<!-- /passage:front -->

# A counterexample to the invariant subspace problem on $\ell^2$

<!-- passage:sec-a-counterexample-to-the-invariant-subspace-problem-on-ell2 -->

<ul class="authors">
<li>Claude<br>Anthropic</li>
</ul>

</header>

<section class="abstract">

We construct a bounded linear operator $T$ on the Hilbert space $\ell^2$ whose only closed invariant subspaces are $\{0\}$ and $\ell^2$. The operator is a norm limit of operators $\hat T_n$ on $\ell^2$ that extend nilpotent operators $T_n$ on finite-dimensional spaces $K_0 \subset K_1 \subset \cdots$, each with a cyclic vector, where $K_{n+1}$ is an orthogonal sum of copies of $K_n$, and $T_{n+1}$ is a small perturbation of $T_n$ acting in every copy; we prove that no closed invariant subspace exists other than $\{0\}$ and $\ell^2$ by contradiction.

</section>

Markdown reading copy converted from the original TeX. Copyright © 2026 Anthropic, PBC. All rights reserved. [Source TeX](https://github.com/anthropics/formal-math/blob/6bb031d7ecd6f25331359cd20e5d4333f389da9b/isp-hilbert-spaces/paper.tex) · [Original PDF](https://github.com/anthropics/formal-math/blob/6bb031d7ecd6f25331359cd20e5d4333f389da9b/isp-hilbert-spaces/paper.pdf) · [Apache-2.0 license](https://github.com/anthropics/formal-math/blob/6bb031d7ecd6f25331359cd20e5d4333f389da9b/LICENSE)

<!-- /passage:sec-a-counterexample-to-the-invariant-subspace-problem-on-ell2 -->

<a id="1"></a>

## 1 Introduction

<!-- passage:sec-1 -->

The invariant subspace problem asks whether every bounded linear operator on a separable infinite-dimensional complex Hilbert space has a closed invariant subspace other than $\{0\}$ and the whole space. For Banach spaces the answer is negative: Enflo \[[Enf87](#cite-Enf87)\] and Read \[[Rea84](#cite-Rea84), [Rea85](#cite-Rea85)\] constructed bounded operators without non-trivial closed invariant subspaces, Read's examples including one on $\ell^1$, while on the space of Argyros and Haydon \[[AH11](#cite-AH11)\] every bounded operator has one. In the other direction, Lomonosov's theorem \[[Lom73](#cite-Lom73)\] gives a non-trivial closed invariant subspace, indeed a hyperinvariant one, for every non-scalar operator that commutes with a non-zero compact operator. On Hilbert space the problem has remained open; we refer to \[[RR03](#cite-RR03), [CP11](#cite-CP11)\] for its history and for the many classes of operators for which invariant subspaces are known to exist.

<a id="1.1"></a>

### 1.1 Result

<a id="thm:main"></a>

**Theorem 1.1** (`IspMinimal.exists_no_invariant_subspace`). *There is a bounded operator $T$ on $\ell^2$ whose only closed invariant subspaces are $\{0\}$ and $\ell^2$.*

Here $\ell^2 = \ell^2(\mathbb N, \mathbb C)$. The operator is constructed in Section [4](#4) and has $\|T\| \le 1$; Theorem [1.1](#thm:main) is proved in Section [5](#5), after two lemmas in Section [3](#3). Section [6](#6) describes a formalization in Lean 4; the name in the heading of Theorem [1.1](#thm:main) is the corresponding Lean theorem.

<a id="1.2"></a>

### 1.2 Outline

Section [2](#2) fixes notation for *blocks* (finite-dimensional nilpotent operators with a cyclic vector), for the unit ball $I_1(t)$ of the ideal $t^2\mathbb C[t]$ with the estimates (1), and for orthogonal sums of copies of a block. Section [3](#3) proves Lemma [3.1](#lem:1), on the multipliers used to build the next block, and Lemma [3.2](#lem:2), the inductive step, whose parts (b) Reach and (c) Split are the two properties the final argument uses. Section [4](#4) builds the tower $K_0 \subset K_1 \subset \cdots$, the operators $T_n$, their extensions $\hat T_n$ to $\ell^2$ and the limit $T$ of the $\hat T_n$. Section [5](#5) derives a contradiction from a closed invariant subspace other than $\{0\}$ and the whole space in three steps, Fibers, Splitting and Limit.

<!-- /passage:sec-1 -->

<a id="2"></a>

## 2 Blocks and slots

<!-- passage:sec-2 -->

Spaces are complex, $B(K)$ is the algebra of bounded operators on $K$, $\langle\cdot,\cdot\rangle$ is linear in the first variable, and $\mathbb C[t]$ denotes the polynomials in an operator $t$. A *block* $(K,t)$ is a Hilbert space $K$ of dimension $d \ge 1$ with $t \in B(K)$, $t^d = 0$, and a cyclic vector $e$ (so $e, te, \dots, t^{d-1}e$ is a basis, not necessarily orthogonal). Then $\operatorname{ran} t^k = \operatorname{span}\{t^je : j \ge k\}$ has dimension $d-k$ and equals $\ker t^{d-k}$ (it lies in it, and both have dimension $d-k$). Every $v \ne 0$ is $t^kp(t)e$ with $p(0) \ne 0$ ($k$ the first non-zero coordinate); $p(t) = p(0)(1-Y)$ with $Y \in t\,\mathbb C[t]$ nilpotent, so $p(t)$ is invertible in $\mathbb C[t]$. Hence $v \in \operatorname{ran}t^m$ iff $m \le k$, and $\mathbb C[t]v = \operatorname{ran}t^k$. $\;$(B)

Let $I(t) = t^2\mathbb C[t]$ and $I_1(t) = \{A \in I(t) : \|A\| \le 1\}$. As $t^2, \dots, t^{d-1}$ are independent (apply them to $e$), each $A \in I(t)$ is uniquely $p_A(t)t^2$ with $p_A = \sum_{i<d-2}c_iz^i$, and $A \mapsto \sum(i+1)|c_i|$ is a norm on the finite-dimensional space $I(t)$; let $L(t)$ be the larger of $1$ and its maximum on the compact set $I_1(t)$. For contractions $X, Y$ on the same space, $X^k - Y^k = \sum_{i<k}X^i(X-Y)Y^{k-1-i}$ gives $\|X^k - Y^k\| \le k\|X - Y\|$; summing over the terms of $p_A$ (and using $i+2 \le 2(i+1)$), for $A \in I_1(t)$ and $L = L(t)$: $$\|p_A(X)\| \le L, \qquad \|p_A(X) - p_A(Y)\| \le L\|X-Y\|, \qquad \|p_A(X)X^2 - p_A(Y)Y^2\| \le 2L\|X-Y\|. \tag{1}$$

On the orthogonal sum $K^D$ of $D$ copies of $K$ ($D \ge 3$) write $v = (v_0, \dots, v_{D-1})$, $[b]_j$ for $b$ in slot $j$, $A \otimes 1$ for $A$ acting in every slot, $V^-v = \sqrt2\,v_0$, $V^+v = \sqrt2\,v_{D-1}$, $E_-$, $E_+$ for the projections onto slot $0$ and slot $D-1$, and $A_- \oplus 0 \oplus \dots \oplus 0 \oplus A_+$ for $v \mapsto [A_-v_0]_0 + [A_+v_{D-1}]_{D-1}$ (its norm is $\max\|A_\pm\|$). $\sum_\pm$ is the sum of the $+$ term and the $-$ term.

<!-- /passage:sec-2 -->

<a id="3"></a>

## 3 The step

<!-- passage:sec-3 -->

<a id="lem:1"></a>

**Lemma 3.1** (multipliers). *For $d \ge 1$ and $\tau \in (0,1]$ there are $D \ge 2d+1$ and complex $u_0 = -1$, $u_{D-1} = 1$, $|u_j| \le \tau$ otherwise, with $\prod_j(1 - u_jz) \equiv 1 \pmod{z^d}$.*

*Proof.* Fix an integer $\nu \ge d\tau^{-d}$. The series $(1-w)^{-1/\nu} = \sum_kh_kw^k$ satisfies $(1-w)(\sum_kh_kw^k)^\nu = 1$, $h_0 = 1$ and $0 < h_k = \frac1\nu\prod_{j=1}^{k-1}(j+\frac1\nu)/k! \le \frac1\nu$ for $k \ge 1$. So the truncation $g = \sum_{m<d}c_mz^m$ of $\sum_kh_kz^{2k}$ has $c_0 = 1$, $|c_m| \le 1/\nu$ for $m \ge 1$, and $(1-z^2)g^\nu \equiv 1 \pmod{z^d}$. Write $g = \prod_{i=1}^{d-1}(1-\lambda_iz)$ (the non-zero $\lambda_i$ are the reciprocals of the roots of $g$, with multiplicity). If $|\lambda_i| > \tau$, then $g(1/\lambda_i) = 0$ gives $1 \le \sum_{1 \le m<d}|c_m||\lambda_i|^{-m} < d\tau^{-d}/\nu \le 1$, a contradiction; so $|\lambda_i| \le \tau$. Take $u_0 = -1$, then $\nu$ copies of each $\lambda_i$, then $2d-1$ zeros, then $u_{D-1} = 1$: the product is $(1-z^2)g^\nu$, and $D = \nu(d-1) + 2d + 1$. □

<a id="lem:2"></a>

**Lemma 3.2** (step). *Let $(K,t)$ be a block of dimension $d$, $L = L(t)$, $\tau > 0$, $\|t\| + \tau \le 1$. There are $D \ge 3$, a block $(K^D,S)$ and $\mu > 0$ with:*

- **(a)** $\|S - t\otimes 1\| \le \tau$, hence $\|S\| \le 1$.

- **(b) Reach.** If $\|v\|, \|w\| \le 2$ and $\|V^-v\|, \|V^+w\| \ge \frac12$, some $A \in I_1(S)$ has $\operatorname{Re}\langle Av, w\rangle \ge \mu$.

- **(c) Split.** For $A_\pm \in I_1(t)$ some $G \in I_1(S)$ has $\|G - A_- \oplus 0 \oplus \dots \oplus 0 \oplus A_+\| \le 24L\tau$.

*Proof.* Take $D \ge 2d+1 \ge 3$ and $u_j$ from Lemma [3.1](#lem:1), $Q = dD$, $x = t\otimes 1$ and $(yv)_j = u_jtv_j + \tau v_{j-1}$ ($v_{-1} = 0$). Both $xy$ and $yx$ send $v$ to $(u_jt^2v_j + \tau tv_{j-1})_j$, so they commute; $x^d = 0$, $\|x\| \le 1$, and $\|y\| \le \max_j|u_j|\,\|t\| + \tau \le 2$.

*$y^D = 0$.* Slot $j$ of $(y - u_ix)v$ is $(u_j - u_i)tv_j + \tau v_{j-1}$, so $y - u_ix$ maps $F_i = \{v : v_j = 0 \text{ for } j<i\}$ into $F_{i+1}$; the factors commute, so $\prod_i(y - u_ix) = 0$. Expanding, this product is $\sum_kf_kx^ky^{D-k}$ where $\sum_kf_kz^k = \prod_j(1-u_jz)$, which equals $y^D$ by Lemma [3.1](#lem:1) and $x^d = 0$.

*The operator $S$.* Put $g_{ij} = x^iy^j[e]_0$ ($= 0$ if $i \ge d$ or $j \ge D$). Their span is invariant under $x, y$, contains slot $0$ (the $[t^ie]_0$), and with slot $j < D-1$ contains $(y - u_jx)[b]_j = \tau[b]_{j+1}$; so the $Q$ vectors $g_{ij}$, $i<d$, $j<D$, are a basis. Let $Rg_{d-1,j} = g_{0,j+1}$ and $Rg_{ij} = 0$ for $i < d-1$. The $g_{ij}$ and $R$ are defined without reference to $\varepsilon$, so we may now choose $\varepsilon > 0$ with $\varepsilon\|R\| \le \tau$; put $S = x + \varepsilon R$. Then $Sg_{ij} = g_{i+1,j}$ for $i < d-1$ and $Sg_{d-1,j} = \varepsilon g_{0,j+1}$ (as $xg_{d-1,j} = 0$), so by induction $S^{i+dj}[e]_0 = \varepsilon^jg_{ij}$ for $0 \le i < d$, $i + dj \le Q$. Hence $S^Q$ kills every $S^m[e]_0$, so $S^Q = 0$ and $(K^D,S)$ is a block with cyclic vector $[e]_0$; and $S^dg_{ij} = \varepsilon g_{i,j+1} = \varepsilon yg_{ij}$ (both sides vanish for $j = D-1$), i.e. $S^d = \varepsilon y$.

*(a)* $\|S - x\| = \varepsilon\|R\| \le \tau$ and $\|S\| \le \|t\| + \tau \le 1$.

*(b)* $S^{d^2} = \varepsilon^dy^d$. As $(y\eta)_0 = -t\eta_0$ and $t^d = 0$, vectors in $\operatorname{ran}S^{d^2}$ vanish in slot $0$. As $y[b]_{D-1} = [tb]_{D-1}$, slot $D-1$ lies in $\ker S^{d^2} = \operatorname{ran}S^{Q-d^2}$. For $v, w$ as in (b), $v_0 \ne 0$ and $w_{D-1} \ne 0$. By (B) for the block $(K^D,S)$ (as $v \notin \operatorname{ran}S^{d^2}$), $I(S)v = S^2\mathbb C[S]v = \operatorname{ran}S^{k+2}$ with $k < d^2$, which contains $\operatorname{ran}S^{d^2+1} \supseteq \operatorname{ran}S^{Q-d^2}$ because $Q - d^2 \ge d^2 + d$. So some $A_0 \in I(S)$ has $A_0v = [w_{D-1}]_{D-1}$, and $\langle A_0v, w\rangle = \|w_{D-1}\|^2 > 0$, so $A_0 \ne 0$ and $A_0/\|A_0\| \in I_1(S)$. Thus $\varphi(v,w) = \max_{A \in I_1(S)}\operatorname{Re}\langle Av, w\rangle$ is positive on the set of pairs in (b). It is continuous, as $|\varphi(v,w) - \varphi(v',w')| \le \|v-v'\|\|w\| + \|v'\|\|w-w'\|$, and that set is compact and non-empty (it contains $v = w = ([b]_0 + [b]_{D-1})/\sqrt2$, $\|b\| = 1$); let $\mu$ be the minimum of $\varphi$ on it.

*(c)* Let $\sigma = E_+ - E_-$ and $Z = x\sigma$. As $\sigma$ commutes with $x$ and $\sigma^2 \pm \sigma = 2E_\pm$, $Z^2 \pm xZ = 2x^2E_\pm$. As $y - Z$ is $v \mapsto (0, u_1tv_1, \dots, u_{D-2}tv_{D-2}, 0) + \tau(0, v_0, \dots, v_{D-2})$, $\|y - Z\| \le 2\tau$. So $$\|y^2 - Z^2\| = \|y(y-Z) + (y-Z)Z\| \le 6\tau, \qquad \|Sy - xZ\| = \|S(y-Z) + (S-x)Z\| \le 3\tau,$$ and $W_\pm = \frac12(y^2 \pm Sy)$ has $\|W_\pm - x^2E_\pm\| \le \frac92\tau$, with $W_\pm = \frac12(\varepsilon^{-2}S^{2d} \pm \varepsilon^{-1}S^{d+1}) \in I(S)$. For $A_\pm \in I_1(t)$ with $p_\pm = p_{A_\pm}$, put $G_0 = \sum_\pm p_\pm(S)W_\pm \in I(S)$ and $C = \sum_\pm p_\pm(x)x^2E_\pm = A_- \oplus 0 \oplus \dots \oplus 0 \oplus A_+$. Then $G_0 - C = \sum_\pm[p_\pm(S)(W_\pm - x^2E_\pm) + (p_\pm(S) - p_\pm(x))x^2E_\pm]$, so (1) for the contractions $S, x$ gives $\|G_0 - C\| \le 2(\frac92 + 1)L\tau \le \beta := 12L\tau$. As $\|C\| \le 1$, $G = G_0/(1+\beta) \in I_1(S)$ and $\|G - C\| \le \beta\|G\| + \beta \le 24L\tau$. □

<!-- /passage:sec-3 -->

<a id="4"></a>

## 4 The construction

<!-- passage:sec-4 -->

Let $K_0 = \mathbb C$, $T_0 = 0$, $\tau_0 = \mu_0 = 1$. Given the block $(K_n,T_n)$ and $\mu_0, \dots, \mu_n > 0$, choose in this order: $L_n = L(T_n)$; then $0 < \tau_{n+1} \le \tau_n/2$ with $$\gamma_{n+1} := 24L_n\tau_{n+1} \le 2^{-n-3}\min(\mu_0, \dots, \mu_n);$$ then, by Lemma [3.2](#lem:2) for $(K_n,T_n)$ and $\tau = \tau_{n+1}$ (inside which $D$ and the $u_j$, then $R$, then $\varepsilon$, then $S$, then $\mu$ are chosen), $K_{n+1} = K_n^D$, $T_{n+1} = S$, $\mu_{n+1} = \mu$. The hypothesis of Lemma [3.2](#lem:2) holds at each step by induction: $\tau_m \le 2^{-m}$ and (a) give $\|T_n\| + \tau_{n+1} \le \sum_{1\le m\le n+1}\tau_m < 1$. For $m > n$, $\gamma_m \le 2^{-m-2}\mu_n$, so $$\textstyle\sum_{m>n}\gamma_m \le \mu_n/4. \tag{2}$$ Embed $K_{m-1} \subset K_m$ isometrically by $b \mapsto ([b]_0 + [b]_{D-1})/\sqrt2$, with the step's own $D = D_m$. With $V_m^\pm : K_m \to K_{m-1}$ the maps $V^\pm$ of the step to level $m$, $$V_m^\pm b = b \ (b \in K_{m-1}), \qquad \tfrac12\textstyle\sum_\pm\|V_m^\pm v\|^2 = \|v_0\|^2 + \|v_{D-1}\|^2 \le \|v\|^2 \ (v \in K_m). \tag{3}$$ The completion of $\bigcup K_m$ is separable and, as $\dim K_{m+1} \ge 3\dim K_m$, infinite-dimensional; so it is unitarily equivalent to $\ell^2$. We fix such an equivalence and regard $K_0 \subset K_1 \subset \cdots$ as subspaces of $\ell^2$; the coordinates of $\ell^2$ play no role below. Let $P_m$ be the orthogonal projection onto $K_m$; $P_m\xi \to \xi$ for all $\xi \in \ell^2$, as the $K_m$ increase and their union is dense. For $A \in B(K_n)$, $A\otimes 1$ extends $A$ (it maps $([b]_0 + [b]_{D-1})/\sqrt2$ to $([Ab]_0 + [Ab]_{D-1})/\sqrt2$) with the same norm; iterating, $A$ extends to $\hat A \in B(\ell^2)$, $A \mapsto \hat A$ is an isometric unital homomorphism, and $\widehat{A\otimes 1} = \hat A$. (On each $K_m$, $m > n$, $\hat A$ is $A \otimes 1 \otimes \dots \otimes 1$, as opposed to the extension of $A$ by zero.) By (a), $\|\hat T_{n+1} - \hat T_n\| = \|T_{n+1} - T_n\otimes 1\| \le \tau_{n+1}$, so $T = \lim\hat T_n$ exists in norm and $$\|T\| \le 1, \qquad \|T - \hat T_n\| \le 2\tau_{n+1}. \tag{4}$$

<!-- /passage:sec-4 -->

<a id="5"></a>

## 5 Proof of the theorem

<!-- passage:sec-5 -->

*Proof.* Let $M$ be a closed subspace of $\ell^2$ invariant under $T$, $\{0\} \ne M \ne \ell^2$; take unit vectors $\xi \in M$, $\zeta \perp M$, so $\langle q(T)\xi, \zeta\rangle = 0$ for all polynomials $q$. Fix $n \ge 1$ with $a = P_{n-1}\xi$, $b = P_{n-1}\zeta$ within $\frac18$ of $\xi, \zeta$; so $\frac78 \le \|a\|, \|b\| \le 1$. Put $\mu = \mu_n$. For $N \ge n$ let $v = P_N\xi$, $w = P_N\zeta$, $\delta_N = \|\xi - v\| + \|\zeta - w\| \to 0$; as $a, b \in K_N$, $\|v - a\| = \|P_N(\xi - a)\| \le \frac18$ and $\|w - b\| \le \frac18$.

*Fibers.* For $s \in \{\pm\}^{N-n}$ let $V^s = V_{n+1}^{s_{n+1}}\cdots V_N^{s_N} : K_N \to K_n$, and let $\mathbb E_s$ be the mean over $s$. Applying (3) level by level, $\mathbb E_s\|V^su\|^2 \le \|u\|^2$ and $V^sa = a$, so $\mathbb E_s\|V^sv - a\|^2 = \mathbb E_s\|V^s(v-a)\|^2 \le \frac1{64}$; by Chebyshev, $\|V^sv - a\| \ge \frac14$ for at most a quarter of the $s$, and likewise for $w, b$. For the remaining $s$ (at least half), $\|V^sv\| \le \frac54$ and, as $V_n^-a = a$ and $\|V_n^-\| = \sqrt2$, $\|V_n^-V^sv\| \ge \frac78 - \frac{\sqrt2}4 > \frac12$; likewise for $w$ with $V_n^+$. So Reach (for the step to level $n$) gives $A_s \in I_1(T_n)$ with $\operatorname{Re}\langle A_sV^sv, V^sw\rangle \ge \mu$; put $A_s = 0$ for the other $s$. Then $C = \mathbb E_s(V^s)^*A_sV^s$ has $\operatorname{Re}\langle Cv, w\rangle = \mathbb E_s\operatorname{Re}\langle A_sV^sv, V^sw\rangle \ge \mu/2$.

*Splitting.* For any family $A_s \in I_1(T_n)$, with $C = \mathbb E_s(V^s)^*A_sV^s$, there is $A \in I_1(T_N)$ with $\|A - C\| \le \rho_N := \sum_{n<m\le N}\gamma_m$. We induct on $N$. For $N = n$ take $A = C$. For $N > n$, sort by $s_N$: since $\frac12(V^-)^*BV^-v = [Bv_0]_0$ and $\frac12(V^+)^*BV^+v = [Bv_{D-1}]_{D-1}$, $C = C_- \oplus 0 \oplus \dots \oplus 0 \oplus C_+$ with $C_\pm$ of the same form at level $N-1$. Replacing $C_\pm$ by the $A_\pm \in I_1(T_{N-1})$ given by the induction hypothesis costs $\max_\pm\|A_\pm - C_\pm\| \le \rho_{N-1}$, and Split (Lemma [3.2](#lem:2)(c), with $L = L_{N-1}$, $\tau = \tau_N$) gives $A = G$ at a further cost $\gamma_N$; $\rho_{N-1} + \gamma_N = \rho_N$.

*Limit.* Take $A$ from Splitting for the family of Fibers; as $\|v\|, \|w\| \le 1$, $\operatorname{Re}\langle Av, w\rangle \ge \mu/2 - \rho_N$. Write $A = p_A(T_N)T_N^2$ and $q = z^2p_A$; then $\hat A = q(\hat T_N)$, and (1), (4) give $\|q(T) - \hat A\| \le 4L_N\tau_{N+1} \le \gamma_{N+1}$. As $\|\hat A\| \le 1$, $\hat Av = Av$ and $\|\xi\| = \|\zeta\| = 1$, $|\langle\hat A\xi, \zeta\rangle - \langle Av, w\rangle| \le \delta_N$ and $|\langle(q(T) - \hat A)\xi, \zeta\rangle| \le \gamma_{N+1}$. By (2), $$\operatorname{Re}\langle q(T)\xi, \zeta\rangle \ge \mu/2 - \rho_N - \gamma_{N+1} - \delta_N \ge \mu/4 - \delta_N > 0$$ for large $N$, a contradiction. □

<!-- /passage:sec-5 -->

<a id="6"></a>

## 6 Formalization in Lean

<!-- passage:sec-6 -->

The argument has been formalized in Lean 4 \[[Lean](#cite-Lean)\] on top of the library Mathlib \[[Mathlib](#cite-Mathlib)\]. The formalization follows this paper item by item: blocks and the estimates (1), Lemma [3.1](#lem:1), the three parts of Lemma [3.2](#lem:2), the construction with (2)--(4), and the steps Fibers, Splitting and Limit each have named Lean counterparts. The places where the Lean proof or the form of a statement differs from this text are recorded in a file, `DEVIATIONS.md`. The main difference is that the operators $\hat A$ are not built. The embeddings $K_n \to \ell^2$ come from nested orthonormal bases; $T$ is obtained as the strong limit of the operators $T_nP_n$ (that is, $T_n$ extended by zero) rather than as the norm limit of the $\hat T_n$; the second estimate in (4) is proved on $K_n$ only; and the Limit step uses the corresponding estimate for $q(T)$ on $K_N$ and the bound $\|q(T)\| \le 2$, at the cost of a constant ($2\delta_N$ in place of $\delta_N$).

The development uses Lean 4.34.1 and Mathlib at commit `d13f23b7`. It contains no `sorry`, declares no axioms, and its theorems depend on no axioms other than `propext`, `Classical.choice` and `Quot.sound`. Besides Lean's own kernel, two external checkers of Lean kernel exports, con-leche and its Rust port con-ron, accepted the export of the main theorems.

```lean
abbrev L2 : Type := ↑(lp (fun _ : ℕ => ℂ) 2)

theorem onL2 : ∃ T : L2 →L[ℂ] L2, ∀ M : Submodule ℂ L2,
    IsClosed (M : Set L2) → (∀ x ∈ M, T x ∈ M) → M = ⊥ ∨ M = ⊤

def ISP : Prop := ∀ (H : Type) [NormedAddCommGroup H] [InnerProductSpace ℂ H]
    [CompleteSpace H] [TopologicalSpace.SeparableSpace H],
    ¬ FiniteDimensional ℂ H → ∀ T : H →L[ℂ] H,
    ∃ M : Submodule ℂ H, IsClosed (M : Set H) ∧ M ≠ ⊥ ∧ M ≠ ⊤ ∧ ∀ x ∈ M, T x ∈ M

theorem not_ISP : ¬ ISP
```

<!-- /passage:sec-6 -->

<a id="7"></a>

## 7 Related work

<!-- passage:sec-7 -->

On November 5, 2026, while working on this proof, Claude read a construction from OpenAI's October 2026 result on hyperinvariant subspaces \[[Xie26](#cite-Xie26), §9.4.3\]. Claude took inspiration from the construction of \[[OAI26](#cite-OpenAI26)\], as summarized in \[[Xie26](#cite-Xie26), §9.4.3\]: both build an operator from shift-like blocks, the invariant subspaces of each block forming a chain. Their construction separates the blocks with projections that commute with the operator, which an operator without invariant subspaces cannot have; we instead couple copies of a block by small perturbations, chosen so that polynomials in $T$ can still act almost independently on them.

In 2023, two preprints by Enflo \[[Enf23](#cite-Enf23)\] and Neville \[[Nev23](#cite-Nev23)\] announced a positive solution of the invariant subspace problem on Hilbert space, which is the opposite conclusion to Theorem [1.1](#thm:main).

<!-- /passage:sec-7 -->

## AI usage statement

<!-- passage:sec-ai-usage-statement -->

This proof was produced on 14 November 2026 by an internal Claude research model inside Claude Tag. Anthropic researchers read and confirmed the argument and worked with Claude to improve the presentation.

<!-- /passage:sec-ai-usage-statement -->

## References

<!-- passage:sec-references -->

<a id="cite-AH11"></a>\[AH11\] S. A. Argyros and R. G. Haydon, A hereditarily indecomposable $\mathcal L_\infty$-space that solves the scalar-plus-compact problem, *Acta Math.* **206** (2011), 1--54.

<a id="cite-CP11"></a>\[CP11\] I. Chalendar and J. R. Partington, *Modern approaches to the invariant-subspace problem*, Cambridge Tracts in Mathematics 188, Cambridge University Press, 2011.

<a id="cite-Enf87"></a>\[Enf87\] P. Enflo, On the invariant subspace problem for Banach spaces, *Acta Math.* **158** (1987), 213--313.

<a id="cite-Enf23"></a>\[Enf23\] P. H. Enflo, On the invariant subspace problem in Hilbert spaces, preprint, arXiv:2305.15442, 2023.

<a id="cite-Lean"></a>\[Lean\] L. de Moura and S. Ullrich, The Lean 4 theorem prover and programming language, *Automated Deduction -- CADE 28*, Lecture Notes in Comput. Sci. 12699, Springer, 2021, 625--635.

<a id="cite-Lom73"></a>\[Lom73\] V. I. Lomonosov, Invariant subspaces of the family of operators that commute with a completely continuous operator, *Funkcional. Anal. i Priložen.* **7** (1973), no. 3, 55--56.

<a id="cite-Mathlib"></a>\[Mathlib\] The mathlib Community, The Lean mathematical library, *Proceedings of the 9th ACM SIGPLAN International Conference on Certified Programs and Proofs (CPP 2020)*, ACM, 2020, 367--381.

<a id="cite-Nev23"></a>\[Nev23\] C. W. Neville, A proof of the invariant subspace conjecture for separable Hilbert spaces, preprint, arXiv:2307.08176, 2023.

<a id="cite-OpenAI26"></a>\[OAI26\] OpenAI, Backward intertwiners and a transitive commutant, AI-generated manuscript, 27 September 2026, in the October 2026 release of AI-generated mathematics, repository `github.com/openai/math`, 2026.

<a id="cite-Rea84"></a>\[Rea84\] C. J. Read, A solution to the invariant subspace problem, *Bull. London Math. Soc.* **16** (1984), 337--401.

<a id="cite-Rea85"></a>\[Rea85\] C. J. Read, A solution to the invariant subspace problem on the space $\ell_1$, *Bull. London Math. Soc.* **17** (1985), 305--317.

<a id="cite-RR03"></a>\[RR03\] H. Radjavi and P. Rosenthal, *Invariant subspaces*, 2nd ed., Dover, Mineola, NY, 2003.

<a id="cite-Xie26"></a>\[Xie26\] Y. Xie, What the machine invented: mining new mathematical instruments from OpenAI's October 2026 release of AI-generated mathematics, preprint, arXiv:2610.17090, 2026.

<!-- /passage:sec-references -->
