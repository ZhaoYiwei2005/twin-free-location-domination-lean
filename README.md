# Twin-Free Location-Domination: Breaking the $\frac{5}{8}n$ Barrier to $\left\lfloor \frac{3}{5}n \right\rfloor$ (Lean 4 Formal Proof)

A complete, self-contained, machine-checked Lean 4 proof of new general upper bounds on the **locating number** $L(G)$ and **locating-domination number** $\gamma_L(G)$ of twin-free graphs, establishing $\gamma_L(G) \le \left\lfloor \frac{3}{5} n \right\rfloor$ and strictly improving the $\left\lceil \frac{5}{8} n \right\rceil$ world record toward the **Garijo–González–Márquez Location-Domination Conjecture (2014)**.

## Problem Background and Main Theorems

Let $G = (V, E)$ be a finite simple graph on $n = |V|$ vertices:

- $G$ is **twin-free** if no two distinct vertices $u, v \in V$ share the same open neighborhood ($N(u) = N(v)$, false twins) or closed neighborhood ($N[u] = N[v]$, true twins). Equivalently, every pair $u \ne v$ is separated by some third vertex $z \notin \{u, v\}$ (`isTwinFree_iff_ne_neighborSet`).
- A set $S \subseteq V$ is **locating** if $N(u) \cap S \ne N(v) \cap S$ for all distinct $u, v \in V \setminus S$. The **locating number** $L(G)$ is the minimum cardinality of a locating set.
- A set $S \subseteq V$ is **locating-dominating** if it is locating and dominating ($N(u) \cap S \ne \emptyset$ for all $u \in V \setminus S$). The **locating-domination number** $\gamma_L(G)$ is the minimum cardinality of a locating-dominating set.

In 2014, D. Garijo, A. González, and A. Márquez conjectured that every twin-free graph $G$ on $n$ vertices without isolated vertices satisfies $\gamma_L(G) \le \lfloor n / 2 \rfloor$. Previous general upper bounds were:

| Year | Authors | General Upper Bound on $\gamma_L(G)$ | Coefficient |
| :--- | :--- | :--- | :---: |
| 2014 | Garijo, González, Márquez | $\lfloor \frac{2}{3} n \rfloor + 1$ | $0.667 n$ |
| 2016 | Foucaud, Henning, Löwenstein, Sasse (*Discrete Math.*) | $\lfloor \frac{2}{3} n \rfloor$ | $0.667 n$ |
| 2025 | Bousquet, Chuet, Falgas-Ravry, Jacques, Morelle (*Discrete Math.* 348(2)) | $\lceil \frac{5}{8} n \rceil$ | $0.625 n$ |
| **This proof** | **Machine-checked in Lean 4** | **$\left\lfloor \frac{3}{5} n \right\rfloor$** | **$0.600 n$** |

Notice that $\left\lfloor \frac{3}{5} n \right\rfloor \le \left\lceil \frac{5}{8} n \right\rceil - 1$ for **every** integer $n \ge 1$.

### Main Theorems Formalized

1. **Theorem A (`five_mul_locatingNumber_le`, `exists_locating_five_mul_card_le`):**
   *For every finite twin-free simple graph $G$ on $n \ge 1$ vertices,*
   $$5 L(G) \le 3n - 2, \qquad\text{i.e.,}\qquad L(G) \le \left\lfloor \frac{3n - 2}{5} \right\rfloor.$$
   (Exact at $P_4$, where $n = 4$ and $L(P_4) = 2$.)

2. **Theorem B (`five_mul_locatingDominationNumber_le`, `locatingDominationNumber_le_three_fifths`):**
   *For every finite twin-free simple graph $G$ on $n$ vertices without isolated vertices,*
   $$5 \gamma_L(G) \le 3n, \qquad\text{i.e.,}\qquad \gamma_L(G) \le \left\lfloor \frac{3n}{5} \right\rfloor.$$

3. **Theorem C (`five_mul_locatingDominationNumber_le_all_twinFree`):**
   *For every finite twin-free simple graph $G$ on $n$ vertices (allowing a unique isolated vertex),*
   $$5 \gamma_L(G) \le 3n + 2, \qquad\text{i.e.,}\qquad \gamma_L(G) \le \left\lfloor \frac{3n + 2}{5} \right\rfloor.$$
   (Exact at $K_1$ and $P_4 + K_1$.)

## Proof Architecture

The proof is completely elementary and self-contained, proceeding from first principles in six steps:

1. **Bondy's Minimal Separating Set Bound (`card_add_one_le_of_minimal_separating`):**
   Let $S_0$ be a minimum locating set of $G$ ($|S_0| = s$, $A = V \setminus S_0$, $|A| = a = n - s$), and let $S_{\text{ess}} \subseteq S_0$ be an inclusion-minimal subset separating $A$ ($|S_{\text{ess}}| = e$). Adding elements of $S_{\text{ess}}$ one by one strictly increases the number of distinct $A$-signatures at each step, yielding $e \le a - 1$.

2. **Fiber Decomposition (`exists_unique_partner`, `cluster_agree_on_S0`):**
   Let $R = S_0 \setminus S_{\text{ess}}$ ($|R| = r = s - e$). By minimality of $S_0$, each $w \in R$ agrees on $S_0 \setminus \{w\}$ with a unique vertex $\phi(w) \in A$. Set $A_{\ge 1} = \phi(R)$, $A_0 = A \setminus A_{\ge 1}$, $F_x = \phi^{-1}(x)$, and $C_x = F_x \cup \{x\}$. Each cluster $C_x$ is homogeneous to $S_0 \setminus F_x$ and induces either a clique or an independent set.

3. **Killer Lemma 1 — Homogeneity Between Fibers (`killer_lemma_1`, `cluster_separated_by_A0`):**
   For distinct $x, y \in A_{\ge 1}$ and $w \in F_x$, $y$ must have the same adjacency to $w$ and $x$ (otherwise swapping $(S_0 \setminus \{w, w_y\}) \cup \{y\}$ for any $w_y \in F_y$ yields a smaller locating set). Since $G$ is twin-free, all pairs inside $C_x$ are separated by $A_0$.

4. **Killer Lemma 2 — Disjoint Supports & Exact Trimming (`support_disjoint`, `exists_U_prime`):**
   The separator supports $U_x \subseteq A_0$ of distinct fibers are pairwise disjoint (otherwise swapping $(S_0 \setminus \{w_x, w_y\}) \cup \{z\}$ beats $S_0$). For each $x \in A_{\ge 1}$, a minimal subset $U'_x \subseteq U_x$ separating $C_x$ satisfies $|U'_x| \le |F_x|$ (by Bondy) and $|U'_x| \ge |F_x|$ (by swapping $(S_0 \setminus F_x) \cup U'_x$), hence $|U'_x| = |F_x|$. Their disjoint union $U' = \bigsqcup_{x \in A_{\ge 1}} U'_x \subseteq A_0$ has cardinality $|U'| = r$, separates every $C_x$, and contains no isolated vertices.

5. **Separator Symmetry, Ore's Theorem, and $E''_1 = \emptyset$ (`exists_S_need_locating`):**
   Let $S_{\text{need}} \subseteq S_{\text{ess}}$ be a minimal subset separating $A_{\text{rem}} = A \setminus U'$ (so $|S_{\text{need}}| \le a - r - 1$), and set $E'' = S_{\text{ess}} \setminus S_{\text{need}}$.
   - $U' \cup S_{\text{need}}$ separates $A_{\text{rem}} \cup R$.
   - Partition $E'' = E''_1 \sqcup E''_2$, where $E''_1$ consists of vertices colliding with a unique (and injective) partner $w(v) \in R$ on $A \cup S_{\text{need}}$.
   - Every $v \in E''_1$ has a separator of $\{v, w(v)\}$ inside $E'' \setminus \{v\}$, and by Killer Lemma 1 this separator relation is **symmetric** on $E''_1$!
   - Applying **Ore's Domination Theorem** (`exists_dominating_half`, proved via a maximum independent set) to the non-isolated subgraph $E''_{11} \subseteq E''_1$ gives $T_1 \subseteq E''_{11}$ with $2|T_1| \le |E''_{11}|$.
   - The set $S^\star = U' \cup S_{\text{need}} \cup E''_2 \cup T_1$ is locating of size $\le r + |S_{\text{need}}| + |E''_2| + |T_1| = s - (|E''_{11}| - |T_1|) - |E''_{12}|$, forcing $E''_1 = \emptyset$ by minimality of $S_0$.
   - Consequently, **$A \cup S_{\text{need}}$ is a locating set**, yielding $e + r = s \le a + |S_{\text{need}}| \le 2a - r - 1$, i.e. $e + 2r \le 2a - 1$. Adding $e \le a - 1$ gives $2s \le 3a - 2$, hence $5s \le 3n - 2$ (**Theorem A**).

6. **Eliminating the $+1$ Domination Loss via $G^+$ (`five_mul_locatingDominationNumber_le`):**
   For an isolate-free twin-free graph $G$, adjoining one isolated dummy vertex $v_\emptyset$ yields a twin-free graph $G^+$ on $n + 1$ vertices with $L(G^+) = \gamma_L(G)$ and a minimum locating set $S_0 \subseteq V(G)$ (so $v_\emptyset \in A$). Since $v_\emptyset$ is isolated, $v_\emptyset \notin U'$, so $v_\emptyset \in A \setminus U'$. Deleting $v_\emptyset$ from $A \cup S_{\text{need}}$ preserves locating in $G^+$ (every $z \in E''$ has a neighbor in $A \setminus \{v_\emptyset\}$; every $w \in F_{v_\emptyset}$ has a neighbor in $A \setminus \{v_\emptyset\}$ by isolate-freeness of $G$; every $w \in F_x$ with $x \ne v_\emptyset$ has a neighbor in $S_{\text{need}}$ since $S_{\text{need}}$ separates $x$ from $v_\emptyset$). This saves one vertex, giving $e + 2r \le 2a^+ - 2$; adding $e \le a^+ - 1$ yields $2s \le 3a^+ - 3 = 3(n - s)$, hence $5\gamma_L(G) \le 3n$ (**Theorem B**).

## Repository Layout

| File | Lines | Description |
| :--- | :---: | :--- |
| `TwinFreeLocationDomination/Defs.lean` | 214 | Core definitions (`IsTwinFree`, `HasNoIsolated`, `IsLocating`, `IsLocatingDominating`, `locatingNumber`, `locatingDominationNumber`), equivalence with open/closed neighborhoods, minimal separating sets |
| `TwinFreeLocationDomination/Combinatorics.lean` | 156 | Self-contained proofs of Bondy's minimal separating set theorem (`card_add_one_le_of_minimal_separating`) and Ore's domination theorem (`exists_dominating_half`) |
| `TwinFreeLocationDomination/Structure.lean` | 580 | `MinLocCore`, fiber decomposition `φ`, homogeneity, Killer Lemma 1 (`killer_lemma_1`), Killer Lemma 2 (`support_disjoint`, `card_minimal_sep_cluster_eq`), and exact trimmed separator union `U'` (`exists_U_prime`) |
| `TwinFreeLocationDomination/MainBound.lean` | 757 | Master no-collision theorem (`exists_S_need_locating`), Theorem A (`five_mul_locatingNumber_le`), Theorem B (`five_mul_locatingDominationNumber_le`, `locatingDominationNumber_le_three_fifths`), and Theorem C (`five_mul_locatingDominationNumber_le_all_twinFree`) |
| `TwinFreeLocationDomination.lean` | 25 | Top-level module re-export |
| `TwinFreeLocationDomination/VerifyAxioms.lean` | 19 | `#print axioms` kernel verification audit |

## Building and Verifying

Requires Lean `v4.36.0` (managed automatically by `elan` via `lean-toolchain`).

```bash
lake exe cache get   # download prebuilt Mathlib oleans (recommended)
lake build TwinFreeLocationDomination TwinFreeLocationDomination.VerifyAxioms
```

### Kernel Axiom Audit

Running `lake build TwinFreeLocationDomination.VerifyAxioms` confirms zero `sorry`s and zero custom axioms; every theorem depends solely on Lean's three standard axioms:

```text
'TwinFreeLocationDomination.isTwinFree_iff_ne_neighborSet' depends on axioms: [propext, Classical.choice, Quot.sound]
'TwinFreeLocationDomination.card_add_one_le_of_minimal_separating' depends on axioms: [propext, Classical.choice, Quot.sound]
'TwinFreeLocationDomination.exists_dominating_half' depends on axioms: [propext, Classical.choice, Quot.sound]
'TwinFreeLocationDomination.MinLocCore.exists_S_need_locating' depends on axioms: [propext, Classical.choice, Quot.sound]
'TwinFreeLocationDomination.exists_locating_five_mul_card_le' depends on axioms: [propext, Classical.choice, Quot.sound]
'TwinFreeLocationDomination.five_mul_locatingNumber_le' depends on axioms: [propext, Classical.choice, Quot.sound]
'TwinFreeLocationDomination.exists_locatingDominating_five_mul_card_le' depends on axioms: [propext, Classical.choice, Quot.sound]
'TwinFreeLocationDomination.five_mul_locatingDominationNumber_le' depends on axioms: [propext, Classical.choice, Quot.sound]
'TwinFreeLocationDomination.locatingDominationNumber_le_three_fifths' depends on axioms: [propext, Classical.choice, Quot.sound]
'TwinFreeLocationDomination.five_mul_locatingDominationNumber_le_all_twinFree' depends on axioms: [propext, Classical.choice, Quot.sound]
```
