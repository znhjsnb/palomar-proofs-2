/-
Copyright 2026 The Formal Conjectures Authors.

Licensed under the Apache License, Version 2.0 (the "License");
you may not use this file except in compliance with the License.
You may obtain a copy of the License at

    https://www.apache.org/licenses/LICENSE-2.0

Unless required by applicable law or agreed to in writing, software
distributed under the License is distributed on an "AS IS" BASIS,
WITHOUT WARRANTIES OR CONDITIONS OF ANY KIND, either express or implied.
See the License for the specific language governing permissions and
limitations under the License.
-/
module

public import Mathlib

/-!
# Erdős Problem 620

*References:*
- [erdosproblems.com/620](https://www.erdosproblems.com/620)
- [BoHi91] Bollobás, B. and Hind, H. R., *Graphs without large triangle free subgraphs*.
  Discrete Math. (1991), 119-131.
- [ErRo62] Erdős, P. and Rogers, C. A., *The construction of certain graphs*.
  Canadian J. Math. (1962), 702-707.
- [MSV26] Morris, R., Sahasrabudhe, J. and Verstraëte, J., *On the Erdős–Rogers function*.
  arXiv:2607.16118 (2026).
- [MuVe24] Mubayi, D. and Verstraëte, J., *On the order of the classical Erdős–Rogers functions*.
  Bull. London Math. Soc. (2025). arXiv:2401.02548.
- [Sh95] Shearer, J. B., *On the independence number of sparse graphs*.
  Random Structures Algorithms (1995), 269-271.
- [Wo13] Wolfovitz, G., *$K_4$-free graphs without large induced triangle-free subgraphs*.
  Combinatorica (2013), 623-631.
-/

@[expose] public section

open Asymptotics Filter

namespace Erdos620

/-- The maximum number of vertices of an induced triangle-free subgraph of `G` -- that is, the
largest size of a vertex set of `G` spanning no triangle. -/

noncomputable def triangleFreeNumber {V : Type*} [Fintype V] (G : SimpleGraph V) : ℕ := by
  classical
  exact (Finset.univ.powerset.filter
    (fun S : Finset V => G.CliqueFreeOn (S : Set V) 3)).sup Finset.card

/-- `f n` is the largest `m` such that every $K_4$-free graph on `n` vertices contains an
induced triangle-free subgraph on `m` vertices. -/
noncomputable def f (n : ℕ) : ℕ :=
  sInf {k : ℕ | ∃ G : SimpleGraph (Fin n), G.CliqueFree 4 ∧ triangleFreeNumber G = k}

/--
$f(n) = n^{1/2 + o(1)}$, which follows from the two bounds above. Formally, and weaker than
them: for every $\varepsilon > 0$, $n^{1/2 - \varepsilon} \le f(n) \le n^{1/2 + \varepsilon}$
for all sufficiently large $n$.
-/
theorem erdos_620.variants.exponent_half :
    ∀ ε > (0 : ℝ), ∀ᶠ n : ℕ in atTop,
      (n : ℝ) ^ ((1 : ℝ) / 2 - ε) ≤ (f n : ℝ) ∧ (f n : ℝ) ≤ (n : ℝ) ^ ((1 : ℝ) / 2 + ε) := by
  sorry

end Erdos620
