import TwinFreeLocationDomination.MainBound

/-!
# Twin-Free Location-Domination: Breaking the $\frac{5}{8}n$ Barrier to $\left\lfloor \frac{3}{5}n \right\rfloor$

This project provides a complete, self-contained, machine-checked Lean 4 proof of new general
upper bounds on the locating number $L(G)$ and the locating-domination number $\gamma_L(G)$ of
twin-free graphs, improving the $\lceil 5n / 8 \rceil$ bound of Bousquet, Chuet, Falgas-Ravry,
Jacques, and Morelle (*Discrete Mathematics* 348(2), 2025) toward the Garijo–González–Márquez
Location-Domination Conjecture ($\gamma_L(G) \le \lfloor n / 2 \rfloor$, 2014).

## Main Results
- `TwinFreeLocationDomination.five_mul_locatingNumber_le`:
  Every twin-free graph $G$ on $n \ge 1$ vertices satisfies $5 L(G) \le 3n - 2$, i.e.,
  $$L(G) \le \left\lfloor \frac{3n - 2}{5} \right\rfloor.$$
- `TwinFreeLocationDomination.five_mul_locatingDominationNumber_le` and
  `TwinFreeLocationDomination.locatingDominationNumber_le_three_fifths`:
  Every twin-free graph $G$ on $n$ vertices without isolated vertices satisfies
  $5 \gamma_L(G) \le 3n$, i.e.,
  $$\gamma_L(G) \le \left\lfloor \frac{3n}{5} \right\rfloor.$$
- `TwinFreeLocationDomination.five_mul_locatingDominationNumber_le_all_twinFree`:
  Every twin-free graph $G$ on $n$ vertices (allowing an isolated vertex) satisfies
  $5 \gamma_L(G) \le 3n + 2$, i.e.,
  $$\gamma_L(G) \le \left\lfloor \frac{3n + 2}{5} \right\rfloor.$$
-/
