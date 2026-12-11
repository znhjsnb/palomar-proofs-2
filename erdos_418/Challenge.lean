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
# Erdos Problem 418: Browkin-Schinzel Non-Cototients

*Reference:*
- `FormalConjectures/ErdosProblems/418.lean`
-/

@[expose] public section

namespace Erdos418

/--
A solution to erdos_418 was shown by Browkin and Schinzel [BrSc95] by showing that any integer of
the form $2^(k + 1)\cdot 509203$ is not of the form $n - \phi(n)$.
-/
theorem erdos_418.variants.soln :
    { 2 ^ (k + 1) * 509203 | k } ⊆ { (n - n.totient : ℕ) | n }ᶜ := by
  sorry

end Erdos418
