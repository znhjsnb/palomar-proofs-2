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
# Erdős Problem 1128 (Explicit Prikry–Mills)

*Reference:*
- `FormalConjectures/ErdosProblems/1128.lean`
-/

@[expose] public section

open Cardinal Set Ordinal Order

namespace Erdos1128

/-- A subset $A_1 \times B_1 \times C_1$ of $A \times B \times C$ is **monochromatic**
under a 2-colouring $f : A \to B \to C \to \operatorname{Fin} 2$ if $f$ is constant on
$A_1 \times B_1 \times C_1$. -/
def IsMonochromaticBox {A B C : Type*} (f : A → B → C → Fin 2)
    (A₁ : Set A) (B₁ : Set B) (C₁ : Set C) : Prop :=
  ∃ c : Fin 2, ∀ a ∈ A₁, ∀ b ∈ B₁, ∀ c' ∈ C₁, f a b c' = c

/-- There is a 2-colouring of $\omega_1^3$ with no monochromatic box
$A_1 \times B_1 \times C_1$ whose three factors are countably infinite.

For each $y<\omega_1$, choose an injection $r(\cdot,y):[0,y)\to\mathbb{N}$.
For $x<y<z$, give $(x,y,z)$ colour 0 exactly when
$r(y,z)<\min(r(x,y),r(x,z))$. Keep this colour under cyclic permutations
and reverse it under transpositions. Give triples with repeated entries colour 0.

For $b<a$, injectivity of the codes makes the set of $c\le a$ for which
$(a,b,c)$ has colour 0 finite. In a colour-0 box with infinite factors, this
forces each element to have a larger element in the next factor in cyclic order.
The ranks of successive pairs along the resulting increasing sequence would
then strictly decrease. Swapping the first two factors turns a colour-1 box
into a colour-0 box. -/
theorem erdos_1128.variants.prikryMills_explicit :
    ∃ (f : {o : Ordinal // o < ω_ 1} →
           {o : Ordinal // o < ω_ 1} →
           {o : Ordinal // o < ω_ 1} → Fin 2),
      ∀ (A₁ B₁ C₁ : Set {o : Ordinal // o < ω_ 1}),
        #A₁ = aleph 0 → #B₁ = aleph 0 → #C₁ = aleph 0 →
        ¬ IsMonochromaticBox f A₁ B₁ C₁ := by
  sorry

/--
**Prikry–Mills counterexample.** There is a set $X$ of cardinality $\aleph_1$
and a 2-colouring of $X^3$ with no monochromatic box
$A_1 \times B_1 \times C_1$ whose three factors are countably infinite.
-/
theorem erdos_1128.prikryMills :
    ∃ (X : Type) (_ : #X = aleph 1) (f : X → X → X → Fin 2),
      ∀ (A₁ B₁ C₁ : Set X),
        #A₁ = aleph 0 → #B₁ = aleph 0 → #C₁ = aleph 0 →
        ¬ IsMonochromaticBox f A₁ B₁ C₁ := by
  sorry

end Erdos1128
