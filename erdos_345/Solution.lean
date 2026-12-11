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
# Erdős Problem 345

*References:*
- [erdosproblems.com/345](https://www.erdosproblems.com/345)
- [ErGr80] Erdős, P. and Graham, R., *Old and new problems and results in combinatorial number
  theory*. Monographies de L'Enseignement Mathematique (1980), p. 55.
- [Ki17] Kim, D., *On the largest integer that is not a sum of distinct positive nth powers*.
  Journal of Integer Sequences 20 (2017), Article 17.7.5.
  [arXiv:1610.02439](https://arxiv.org/abs/1610.02439)
-/

@[expose] public section


/-- The set of subset sums of a set `A ⊆ M`. -/
def subsetSums {M : Type*} [AddCommMonoid M] (A : Set M) : Set M :=
  {n | ∃ B : Finset M, ↑B ⊆ A ∧ n = ∑ i ∈ B, i}

@[gcongr]
theorem subsetSums_mono {M : Type*} [AddCommMonoid M] {A B : Set M} (h : A ⊆ B) :
    subsetSums A ⊆ subsetSums B :=
  fun _ ⟨C, hC⟩ => ⟨C, hC.1.trans h, hC.2⟩

/-- A set `A ⊆ M` is complete if every sufficiently large element of `M` is a subset sum of `A`. -/
def IsAddComplete {M : Type*} [AddCommMonoid M] [Preorder M] (A : Set M) : Prop :=
  ∀ᶠ k in Filter.atTop, k ∈ subsetSums A

namespace IsAddComplete

def thresholds (A : Set ℕ) : Set ℕ :=
  {m | ∀ n, m ≤ n → n ∈ subsetSums A}

noncomputable def threshold (A : Set ℕ) : ℕ :=
  sInf (thresholds A)

theorem threshold_eq_of_isLeast {A : Set ℕ} {a : ℕ} (h : IsLeast (thresholds A) a) :
    threshold A = a :=
  le_antisymm (Nat.sInf_le h.1) (h.2 (Nat.sInf_mem ⟨a, h.1⟩))

end IsAddComplete

namespace Erdos345

open IsAddComplete

/-- The set of $k$-th powers of positive integers. -/

def kthPowers (k : ℕ) : Set ℕ :=
  {x | ∃ n : ℕ, 0 < n ∧ n ^ k = x}

/-- Every set of positive $k$-th powers with $k\geq 1$ is complete [Ki17]. -/
theorem kthPowers_isAddComplete : ∀ k : ℕ, 0 < k → IsAddComplete (kthPowers k) := by
  classical
  intro k hk
  let q : ℕ := 2 ^ k
  have hq : 1 < q := by
    simpa [q] using Nat.pow_lt_pow_right (by decide : 1 < 2) hk
  letI : NeZero q := ⟨by omega⟩
  have sumPairs {ι κ : Type} (u : Finset ι) (v : Finset κ) (F : ι × κ → ℕ) :
      (∑ p ∈ u.product v, F p) = ∑ i ∈ u, ∑ a ∈ v, F (i, a) := by
    change (∑ p ∈ (u ×ˢ v), F p) = _
    rw [Finset.sum_product]
  have blocks (e : ℕ) :
      ∃ (α : Type) (s : Finset α) (f : Fin q → α → ℕ), s.Nonempty ∧
        (∀ i a, f i a % 2 = 1) ∧
        (∀ i j a b, f i a = f j b → i = j ∧ a = b) ∧
        ∀ l ≤ e, ∀ i j, (∑ a ∈ s, f i a ^ l) = ∑ a ∈ s, f j a ^ l := by
    induction e with
    | zero =>
      refine ⟨Unit, {()}, fun i _ => 2 * i.val + 1, ⟨(), by simp⟩, ?_, ?_, ?_⟩
      · intro i a
        change (2 * i.val + 1) % 2 = 1
        omega
      · intro i j a b h
        change 2 * i.val + 1 = 2 * j.val + 1 at h
        exact ⟨Fin.ext (by omega), Subsingleton.elim _ _⟩
      · intro l hl i j
        have hl₀ : l = 0 := by omega
        simp [hl₀]
    | succ e ih =>
      obtain ⟨α, s, f, hs, _, hf, he⟩ := ih
      let B := 2 * q
      let c (v : Fin q) := 2 * v.val + 1
      let g (i : Fin q) (p : Fin q × α) := B * f (i + p.1) p.2 + c p.1
      have hc (v : Fin q) : c v < B := by
        have := v.isLt
        dsimp only [c, B]
        omega
      have expand_sum (i : Fin q) (z l : ℕ) :
          (∑ a ∈ s, (B * f i a + z) ^ l) =
            (∑ t ∈ Finset.range l, B ^ t * z ^ (l - t) * l.choose t *
              (∑ a ∈ s, f i a ^ t)) + B ^ l * (∑ a ∈ s, f i a ^ l) := by
        simp only [add_pow, Finset.sum_range_succ, mul_pow, Nat.sub_self, pow_zero,
          Nat.choose_self, mul_one, Finset.sum_add_distrib, Finset.mul_sum]
        rw [Finset.sum_comm]
        refine congrArg₂ Nat.add ?_ ?_
        · refine Finset.sum_congr rfl fun t _ => ?_
          refine Finset.sum_congr rfl fun a _ => ?_
          change B ^ t * f i a ^ t * z ^ (l - t) * l.choose t =
            B ^ t * z ^ (l - t) * l.choose t * f i a ^ t
          ring
        · refine Finset.sum_congr rfl fun a _ => ?_
          simp
      refine ⟨Fin q × α, (Finset.univ : Finset (Fin q)).product s, g, ?_, ?_, ?_, ?_⟩
      · obtain ⟨a, ha⟩ := hs
        exact ⟨(0, a), by simp [ha]⟩
      · rintro i ⟨v, a⟩
        change ((2 * q) * f (i + v) a + (2 * v.val + 1)) % 2 = 1
        rw [Nat.mul_assoc]
        omega
      · rintro i j ⟨u, a⟩ ⟨v, b⟩ h
        change B * f (i + u) a + c u = B * f (j + v) b + c v at h
        have bound {x y : ℕ} {u v : Fin q} (hxy : B * x + c u = B * y + c v) :
            x ≤ y := by
          by_contra! hlt
          have hm := Nat.mul_le_mul_left B (Nat.succ_le_of_lt hlt)
          rw [Nat.mul_succ] at hm
          have := hc v
          omega
        have hh := le_antisymm (bound h) (bound h.symm)
        have huv : u = v := by
          apply Fin.ext
          rw [hh] at h
          dsimp only [c] at h
          omega
        subst v
        obtain ⟨hij, hab⟩ := hf _ _ _ _ hh
        exact ⟨add_right_cancel hij, Prod.ext rfl hab⟩
      · intro l hl i j
        have hsum (u : Fin q) :
            (∑ p ∈ (Finset.univ : Finset (Fin q)).product s, g u p ^ l) =
              ∑ v : Fin q, ∑ a ∈ s, (B * f (u + v) a + c v) ^ l :=
          sumPairs (Finset.univ : Finset (Fin q)) s (fun p => g u p ^ l)
        rw [hsum i, hsum j]
        simp only [expand_sum, Finset.sum_add_distrib]
        refine congrArg₂ Nat.add ?_ ?_
        · refine Finset.sum_congr rfl fun v _ => ?_
          refine Finset.sum_congr rfl fun t ht => ?_
          have ht' : t ≤ e := by
            have := Finset.mem_range.mp ht
            omega
          rw [he t ht' (i + v) (j + v)]
        · let F (v : Fin q) := B ^ l * (∑ a ∈ s, f v a ^ l)
          have hF (u : Fin q) :
              (∑ v : Fin q, F (u + v)) = ∑ v : Fin q, F v :=
            Equiv.sum_comp (Equiv.addLeft u) F
          exact (hF i).trans (hF j).symm
  obtain ⟨α, s, f, hs, ho, hf, he⟩ := blocks k
  let d := ∑ a ∈ s, f 0 a ^ k
  have hd : 0 < d := by
    obtain ⟨a, ha⟩ := hs
    have := ho 0 a
    exact lt_of_lt_of_le (pow_pos (show 0 < f 0 a by omega) k)
      (Finset.single_le_sum (fun b _ => Nat.zero_le (f 0 b ^ k)) ha)
  let R (n : ℕ) := ∃ t : Finset ℕ, (∀ x ∈ t, 0 < x) ∧ (∑ x ∈ t, x ^ k) = n
  let O (n : ℕ) := ∃ t : Finset ℕ, (∀ x ∈ t, x % 2 = 1) ∧ (∑ x ∈ t, x ^ k) = n
  have digit (r : ℕ) (hr : r ≤ q) : O (d * r) := by
    let F (p : Fin r × α) := f (Fin.castLE hr p.1) p.2
    have hi : Function.Injective F := by
      rintro ⟨i, a⟩ ⟨j, b⟩ h
      change f (Fin.castLE hr i) a = f (Fin.castLE hr j) b at h
      obtain ⟨h₁, h₂⟩ := hf _ _ _ _ h
      have hv := congrArg (fun x : Fin q => x.val) h₁
      change i.val = j.val at hv
      exact Prod.ext (Fin.ext hv) h₂
    refine ⟨((Finset.univ : Finset (Fin r)).product s).image F, ?_, ?_⟩
    · intro x hx
      obtain ⟨p, _, rfl⟩ := Finset.mem_image.mp hx
      exact ho _ _
    · rw [Finset.sum_image (fun _ _ _ _ h => hi h)]
      calc
        (∑ p ∈ (Finset.univ : Finset (Fin r)).product s, F p ^ k) =
            ∑ i : Fin r, ∑ a ∈ s, F (i, a) ^ k :=
          sumPairs (Finset.univ : Finset (Fin r)) s (fun p => F p ^ k)
        _ = ∑ _i : Fin r, d := by
          refine Finset.sum_congr rfl fun i _ => ?_
          exact he k le_rfl (Fin.castLE hr i) 0
        _ = d * r := by simp [nsmul_eq_mul, Nat.mul_comm]
  have join {a b : ℕ} (ha : R a) (hb : O b) : R (q * a + b) := by
    obtain ⟨u, hu, eu⟩ := ha
    obtain ⟨t, ht, et⟩ := hb
    let E := u.image (fun x => 2 * x)
    have hE {x} (hx : x ∈ E) : ∃ y ∈ u, 2 * y = x := Finset.mem_image.mp hx
    have hdis : Disjoint E t := by
      refine Finset.disjoint_left.mpr ?_
      intro x hx hxt
      obtain ⟨y, _, rfl⟩ := hE hx
      have := ht _ hxt
      omega
    refine ⟨E ∪ t, ?_, ?_⟩
    · intro x hx
      rcases Finset.mem_union.mp hx with hx | hx
      · obtain ⟨y, hy, rfl⟩ := hE hx
        have := hu y hy
        omega
      · have := ht x hx
        omega
    · rw [Finset.sum_union hdis, et]
      dsimp only [E]
      rw [Finset.sum_image]
      · simp only [mul_pow, ← Finset.mul_sum, eu, q]
      · intro x _ y _ h
        change 2 * x = 2 * y at h
        omega
  have multiples (m : ℕ) : R (d * m) := by
    induction m using Nat.strong_induction_on with
    | _ m ih =>
      rcases Nat.eq_zero_or_pos m with rfl | hm
      · exact ⟨∅, by simp, by simp⟩
      · have eqn : q * (d * (m / q)) + d * (m % q) = d * m := by
          calc
            _ = d * (m % q + q * (m / q)) := by ring
            _ = _ := by rw [Nat.mod_add_div]
        rw [← eqn]
        exact join (ih _ (Nat.div_lt_self hm hq))
          (digit _ (Nat.mod_lt m (by omega : 0 < q)).le)
  let D := q * d
  have hD : 0 < D := Nat.mul_pos (by omega) hd
  let w (i : ℕ) := 1 + D * (2 * i)
  let L (r : ℕ) := ∑ i ∈ Finset.range r, w i ^ k
  have oddL (r : ℕ) : O (L r) := by
    refine ⟨(Finset.range r).image w, ?_, Finset.sum_image ?_⟩
    · intro x hx
      obtain ⟨i, _, rfl⟩ := Finset.mem_image.mp hx
      change (1 + D * (2 * i)) % 2 = 1
      rw [Nat.mul_left_comm D 2]
      omega
    · intro i _ j _ h
      change 1 + D * (2 * i) = 1 + D * (2 * j) at h
      have h' : 2 * i = 2 * j :=
        Nat.eq_of_mul_eq_mul_left hD (Nat.add_left_cancel h)
      omega
  have modL (r : ℕ) : Nat.ModEq D (L r) r := by
    induction r with
    | zero => simp [L, Nat.ModEq]
    | succ r ih =>
      have hw : Nat.ModEq D (w r) 1 := by
        change (1 + D * (2 * r)) % D = 1 % D
        simp [Nat.add_mod]
      simpa only [L, Finset.sum_range_succ, one_pow, Nat.succ_eq_add_one] using
        ih.add (hw.pow k)
  apply Filter.eventually_atTop.2
  refine ⟨∑ r ∈ Finset.range D, L r, ?_⟩
  intro n hn
  let r := n % D
  have hr : r < D := Nat.mod_lt _ hD
  have hl : L r ≤ n :=
    (Finset.single_le_sum (fun i _ => Nat.zero_le (L i)) (Finset.mem_range.mpr hr)).trans hn
  have hmod : Nat.ModEq D (L r) n :=
    (modL r).trans (show Nat.ModEq D r n from Nat.mod_eq_of_lt hr)
  obtain ⟨m, hm⟩ := (Nat.modEq_iff_dvd' hl).mp hmod
  have en : q * (d * m) + L r = n := by
    rw [← Nat.mul_assoc]
    change D * m + L r = n
    omega
  obtain ⟨t, ht, et⟩ : R n := en ▸ join (multiples m) (oddL r)
  have hp : StrictMono (fun a : ℕ => a ^ k) := by
    intro a b hab
    exact Nat.pow_lt_pow_left hab (by omega)
  refine ⟨t.image (fun a => a ^ k), ?_, ?_⟩
  · intro x hx
    obtain ⟨a, ha, rfl⟩ := Finset.mem_image.mp hx
    exact ⟨a, ht a ha, rfl⟩
  · rw [Finset.sum_image (fun _ _ _ _ h => hp.injective h)]
    exact et.symm

/-- Under the convention $0\in\mathbb{N}$, the threshold of the first powers is $0$:
the empty sum represents $0$, and every positive integer is a singleton sum. -/
theorem isLeast_thresholds_one : IsLeast (thresholds (kthPowers 1)) 0 := by
  refine ⟨fun n _ ↦ ?_, fun m _ ↦ Nat.zero_le m⟩
  rcases Nat.eq_zero_or_pos n with rfl | hn
  · exact ⟨∅, by simp, by simp⟩
  · refine ⟨{n}, ?_, by simp⟩
    intro x hx
    simp only [Finset.coe_singleton, Set.mem_singleton_iff] at hx
    exact ⟨n, hn, by simp [hx]⟩

theorem threshold_one : threshold (kthPowers 1) = 0 :=
  threshold_eq_of_isLeast isLeast_thresholds_one

end Erdos345
