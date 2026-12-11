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
# Erdős Problem 1048

*References:*
- [erdosproblems.com/1048](https://www.erdosproblems.com/1048)
- [EHP58] Erdős, P. and Herzog, F. and Piranian, G., *Metric properties of polynomials*.
  J. Analyse Math. (1958), 125-148.
- [Po61] Pommerenke, Ch., *On metric properties of complex polynomials*. Michigan Math. J.
  (1961), 97-115.
-/

@[expose] public section


namespace Erdos1043

/-- The set $\{ z \in \mathbb{C} : \lvert f(z)\rvert\leq 1\}$ -/
def levelSet (f : Polynomial ℂ) : Set ℂ :=
  {z : ℂ | ‖f.eval z‖ ≤ 1}

end Erdos1043

namespace Erdos1048

open Polynomial Erdos1043

/-- The set $\{ z \in \mathbb{C} : \lvert f(z)\rvert < 1\}$ -/

def openLevelSet (f : Polynomial ℂ) : Set ℂ :=
  {z : ℂ | ‖f.eval z‖ < 1}

private lemma prod_le_prod_real {ι : Type*} {s : Finset ι} {f g : ι → ℝ}
    (hf : ∀ i ∈ s, 0 ≤ f i) (hfg : ∀ i ∈ s, f i ≤ g i) :
    (∏ i ∈ s, f i) ≤ ∏ i ∈ s, g i := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert a s ha ih =>
    rw [Finset.prod_insert ha, Finset.prod_insert ha]
    have hs {i} (hi : i ∈ s) : i ∈ insert a s := Finset.mem_insert_of_mem hi
    have hfa := hf a (Finset.mem_insert_self a s)
    have hfga := hfg a (Finset.mem_insert_self a s)
    exact mul_le_mul hfga (ih (fun i hi => hf i (hs hi)) (fun i hi => hfg i (hs hi)))
      (Finset.prod_nonneg fun i hi => hf i (hs hi)) (hfa.trans hfga)

/--
On the other hand, if $0<r\leq 1$, then the answer is yes, as also shown by Pommerenke [Po61].
-/
theorem erdos_1048.variants.r_le_one (r : ℝ) (hr₀ : 0 < r) (hr₁ : r ≤ 1) (f : ℂ[X])
    (hmonic : f.Monic) (hdeg : f.degree ≥ 1) (hroots : ∀ z ∈ f.roots, ‖z‖ ≤ r) :
    ∃ z ∈ openLevelSet f, ENNReal.ofReal (2 - r) <
      Metric.ediam (connectedComponentIn (openLevelSet f) z) := by
  classical
  let S := openLevelSet f
  let U (a : ℂ) := connectedComponentIn S a
  have hd : 0 < f.natDegree := by
    change 1 ≤ f.natDegree
    rw [degree_eq_natDegree hmonic.ne_zero] at hdeg
    exact_mod_cast hdeg
  have card (p : ℂ[X]) : p.roots.card = p.natDegree :=
    (IsAlgClosed.splits p).natDegree_eq_card_roots.symm
  have pn (s : Multiset ℂ) (g : ℂ → ℂ[X]) (z : ℂ) :
      ‖((s.map g).prod).eval z‖ = (s.map fun a => ‖(g a).eval z‖).prod := by
    induction s using Multiset.induction_on with
    | empty => simp
    | cons a s ih => simp only [Multiset.map_cons, Multiset.prod_cons, eval_mul, norm_mul, ih]
  have nf (p : ℂ[X]) (z : ℂ) :
      ‖p.eval z‖ = ‖p.leadingCoeff‖ * (p.roots.map fun a => ‖z - a‖).prod := by
    have e : C p.leadingCoeff * (p.roots.map fun a => (X : ℂ[X]) - C a).prod = p := by
      apply C_leadingCoeff_mul_prod_multiset_X_sub_C
      exact card p
    conv_lhs => rw [← e]
    simp only [eval_mul, norm_mul, eval_C, pn, eval_sub, eval_X]
  have cp (s : Multiset ℂ) (c : ℝ) : (s.map fun _ => c).prod = c ^ s.card := by
    induction s using Multiset.induction_on with
    | empty => simp
    | cons a s ih => simp [ih, pow_succ, mul_comm]
  have prodLe (s : Multiset ℂ) (g k : ℂ → ℝ) (h : ∀ a ∈ s, 0 ≤ g a ∧ g a ≤ k a) :
      0 ≤ (s.map g).prod ∧ (s.map g).prod ≤ (s.map k).prod := by
    induction s using Multiset.induction_on with
    | empty => simp
    | cons a s ih =>
      obtain ⟨ha, hak⟩ := h a (by simp)
      obtain ⟨hs, hsk⟩ := ih fun b hb => h b (by simp [hb])
      simpa only [Multiset.map_cons, Multiset.prod_cons] using
        And.intro (mul_nonneg ha hs) (mul_le_mul hak hsk hs (ha.trans hak))
  have po (p : ℂ[X]) (hp : 0 < p.natDegree) : IsOpenMap (p.eval ·) := by
    intro V hV
    apply Metric.isOpen_iff.mpr
    rintro _ ⟨b, hb, rfl⟩
    obtain ⟨ε, hε, hB⟩ := Metric.isOpen_iff.mp hV b hb
    have hp' : p ≠ 0 := by rintro rfl; simp at hp
    refine ⟨‖p.leadingCoeff‖ * ε ^ p.natDegree,
      mul_pos (norm_pos_iff.mpr (leadingCoeff_ne_zero.mpr hp')) (pow_pos hε _), ?_⟩
    intro w hw
    by_contra hn
    let k := p - C w
    have hk : k.natDegree = p.natDegree :=
      natDegree_sub_eq_left_of_natDegree_lt (by simpa using hp)
    have hk' : k ≠ 0 := by
      intro e
      rw [e, natDegree_zero] at hk
      omega
    have hl : k.leadingCoeff = p.leadingCoeff := by
      change k.coeff k.natDegree = p.coeff p.natDegree
      rw [hk]
      simp [k, coeff_C, hp.ne, hp.ne']
    have sep (a : ℂ) (ha : a ∈ k.roots) : ε ≤ ‖b - a‖ := by
      by_contra! hab
      apply hn
      refine ⟨a, hB ?_, sub_eq_zero.mp ?_⟩
      · rwa [Metric.mem_ball, dist_comm, dist_eq_norm]
      · simpa only [IsRoot, k, eval_sub, eval_C] using (mem_roots hk').mp ha
    have h := (prodLe k.roots (fun _ => ε) (fun a => ‖b - a‖)
      fun a ha => ⟨hε.le, sep a ha⟩).2
    rw [cp, card, hk] at h
    have low : ‖p.leadingCoeff‖ * ε ^ p.natDegree ≤ ‖k.eval b‖ := by
      rw [nf k b, hl]
      exact mul_le_mul_of_nonneg_left h (norm_nonneg _)
    rw [Metric.mem_ball, dist_comm, dist_eq_norm] at hw
    exact low.not_gt (by simpa only [k, eval_sub, eval_C] using hw)
  let q : ℂ[X] := (f.roots.map fun a => 1 - C (starRingEnd ℂ a) * X).prod
  have nq (z : ℂ) : ‖q.eval z‖ = (f.roots.map fun a => ‖1 - starRingEnd ℂ a * z‖).prod := by
    simp only [q, pn, eval_sub, eval_one, eval_mul, eval_C, eval_X]
  have q0 : ‖q.eval 0‖ = 1 := by simp [nq, cp]
  have cmp (z : ℂ) (hz : ‖z‖ ≤ 1) : ‖f.eval z‖ ≤ ‖q.eval z‖ := by
    rw [nf, hmonic.leadingCoeff, norm_one, one_mul, nq]
    refine (prodLe _ _ _ fun a ha => ⟨norm_nonneg _, ?_⟩).2
    have ha' := (hroots a ha).trans hr₁
    have e : ‖1 - starRingEnd ℂ a * z‖ ^ 2 - ‖z - a‖ ^ 2 =
        (1 - ‖a‖ ^ 2) * (1 - ‖z‖ ^ 2) := by
      simp [Complex.sq_norm, Complex.normSq_apply, Complex.mul_re, Complex.mul_im,
        Complex.sub_re, Complex.sub_im] <;> ring
    have A : 0 ≤ 1 - ‖a‖ ^ 2 := by nlinarith only [mul_self_le_mul_self (norm_nonneg a) ha']
    have Z : 0 ≤ 1 - ‖z‖ ^ 2 := by nlinarith only [mul_self_le_mul_self (norm_nonneg z) hz]
    exact (sq_le_sq₀ (norm_nonneg _) (norm_nonneg _)).mp (by nlinarith only [e, mul_nonneg A Z])
  have qnz (z : ℂ) (hz : ‖z‖ < 1) : q.eval z ≠ 0 := by
    apply norm_pos_iff.mp
    rw [nq]
    have h := (prodLe f.roots (fun _ => 1 - ‖z‖) (fun a => ‖1 - starRingEnd ℂ a * z‖)
      (fun a ha => by
        refine ⟨sub_nonneg.mpr hz.le, ?_⟩
        have hm : ‖starRingEnd ℂ a * z‖ ≤ ‖z‖ := by
          simpa [norm_mul] using mul_le_mul_of_nonneg_right ((hroots a ha).trans hr₁) (norm_nonneg z)
        have ht := norm_sub_norm_le (1 : ℂ) (starRingEnd ℂ a * z)
        rw [norm_one] at ht
        linarith)).2
    rw [cp] at h
    exact (pow_pos (sub_pos.mpr hz) _).trans_le h
  have small : Metric.ball (0 : ℂ) (1 - r) ⊆ S := by
    intro z hz
    have hz' : ‖z‖ < 1 - r := by simpa [Metric.mem_ball] using hz
    change ‖f.eval z‖ < 1
    rw [nf, hmonic.leadingCoeff, norm_one, one_mul]
    have h := (prodLe f.roots (fun a => ‖z - a‖) (fun _ => ‖z‖ + r)
      fun a ha => ⟨norm_nonneg _, (norm_sub_le _ _).trans (add_le_add (le_refl ‖z‖) (hroots a ha))⟩).2
    rw [cp, card] at h
    exact h.trans_lt (pow_lt_one₀ (by positivity) (by linarith) (by omega))
  have hS : IsOpen S :=
    isOpen_lt (show Continuous (fun z : ℂ => ‖f.eval z‖) by fun_prop) continuous_const
  have uopen (a : ℂ) : IsOpen (U a) := by apply hS.connectedComponentIn
  have ueq {a b : ℂ} (hb : b ∈ U a) : U b = U a := by
    dsimp only [U] at hb ⊢
    rw [connectedComponentIn_eq hb]
  have relative {a z : ℂ} (hz : z ∈ closure (U a)) (hs : z ∈ S) : z ∈ U a := by
    obtain ⟨v, hv, hv'⟩ := (mem_closure_iff.mp hz) _ (uopen z) (mem_connectedComponentIn hs)
    rw [← ueq hv', ueq hv]
    exact mem_connectedComponentIn hs
  have ballComp {t : ℝ} {v : ℂ} (hs : Metric.ball (0 : ℂ) t ⊆ S)
      (hv : v ∈ Metric.ball (0 : ℂ) t) : Metric.ball (0 : ℂ) t ⊆ U v := by
    apply (convex_ball (0 : ℂ) t).isPreconnected.subset_connectedComponentIn <;> assumption
  have decrease {p : ℂ[X]} (hp : IsOpenMap (p.eval ·)) {V : Set ℂ} (hV : IsOpen V)
      {b : ℂ} (hb : b ∈ V) (hn : p.eval b ≠ 0) : ∃ z ∈ V, ‖p.eval z‖ < ‖p.eval b‖ := by
    have hc : p.eval b ∈ closure (Metric.ball (0 : ℂ) ‖p.eval b‖) := by
      rw [closure_ball _ (norm_pos_iff.mpr hn).ne']
      simp [Metric.mem_closedBall]
    obtain ⟨_, ⟨z, hz, rfl⟩, hlt⟩ :=
      (mem_closure_iff.mp hc) _ (hp _ hV) (Set.mem_image_of_mem (p.eval ·) hb)
    exact ⟨z, hz, by simpa [Metric.mem_ball] using hlt⟩
  change ∃ z ∈ S, ENNReal.ofReal (2 - r) < Metric.ediam (U z)
  by_contra! hD
  have boundDist {a z v : ℂ} (ha : a ∈ S) (hz : z ∈ closure (U a)) (hv : v ∈ closure (U a)) :
      dist z v ≤ 2 - r := by
    have h := Metric.edist_le_ediam_of_mem hz hv
    rw [Metric.ediam_closure, edist_dist] at h
    exact (ENNReal.ofReal_le_ofReal_iff (by linarith : 0 ≤ 2 - r)).mp (h.trans (hD a ha))
  have findroot {a : ℂ} (ha : a ∈ S) {p : ℂ[X]} (hp : IsOpenMap (p.eval ·))
      (hlt : ‖p.eval a‖ < 1) (hs : ∀ z ∈ closure (U a), ‖p.eval z‖ < 1 → z ∈ S) :
      ∃ z ∈ U a, p.eval z = 0 := by
    have haU : a ∈ U a := mem_connectedComponentIn ha
    have hc : IsCompact (closure (U a)) := by
      apply (isCompact_closedBall a (2 - r)).of_isClosed_subset isClosed_closure
      intro z hz
      exact boundDist ha hz (subset_closure haU)
    obtain ⟨z, hz, hm⟩ := hc.exists_isMinOn ⟨a, subset_closure haU⟩
      (show ContinuousOn (fun v : ℂ => ‖p.eval v‖) (closure (U a)) by fun_prop)
    have least {v : ℂ} (hv : v ∈ U a) : ‖p.eval z‖ ≤ ‖p.eval v‖ := by
      apply isMinOn_iff.mp hm
      exact subset_closure hv
    have hzU := relative hz (hs z hz ((least haU).trans_lt hlt))
    by_contra! hn
    obtain ⟨v, hv, hlt'⟩ := decrease hp (uopen a) hzU (hn z hzU)
    exact (least hv).not_gt hlt'
  by_cases hq : q.natDegree = 0
  · have hq1 (z : ℂ) : ‖q.eval z‖ = 1 := by
      calc
        ‖q.eval z‖ = ‖q.eval 0‖ := by rw [eq_C_of_natDegree_eq_zero hq] <;> simp
        _ = 1 := q0
    have hb : (f.eval ·) '' Metric.ball (0 : ℂ) 1 ⊆ Metric.closedBall (0 : ℂ) 1 := by
      rintro _ ⟨z, hz, rfl⟩
      have hz' : ‖z‖ < 1 := by simpa [Metric.mem_ball] using hz
      simpa [Metric.mem_closedBall, hq1] using cmp z hz'.le
    have hi : (f.eval ·) '' Metric.ball (0 : ℂ) 1 ⊆ Metric.ball (0 : ℂ) 1 := by
      simpa [interior_closedBall] using interior_maximal hb (po f hd _ Metric.isOpen_ball)
    have hs : Metric.ball (0 : ℂ) 1 ⊆ S := by
      intro z hz
      change ‖f.eval z‖ < 1
      simpa [Metric.mem_ball] using hi (Set.mem_image_of_mem (f.eval ·) hz)
    have hz : (0 : ℂ) ∈ Metric.ball (0 : ℂ) 1 := by simp [Metric.mem_ball]
    have hc := closure_mono (ballComp hs hz)
    rw [closure_ball _ one_ne_zero] at hc
    have d := boundDist (hs hz)
      (hc (show (1 : ℂ) ∈ Metric.closedBall (0 : ℂ) 1 by simp [Metric.mem_closedBall]))
      (hc (show (-1 : ℂ) ∈ Metric.closedBall (0 : ℂ) 1 by simp [Metric.mem_closedBall]))
    norm_num [dist_eq_norm] at d
    linarith
  let T := f.roots.toFinset.filter fun a => (0 : ℂ) ∉ closure (U a)
  let K := ⋃ a ∈ (T : Set ℂ), closure (U a)
  have hK : IsClosed K := T.finite_toSet.isClosed_biUnion fun _ _ => isClosed_closure
  have h0K : (0 : ℂ) ∉ K := by
    intro h
    obtain ⟨a, ha, hz⟩ := Set.mem_iUnion₂.mp h
    exact (Finset.mem_filter.mp ha).2 hz
  have qo := po q (Nat.pos_of_ne_zero hq)
  obtain ⟨w, hw, hqw⟩ := decrease qo (Metric.isOpen_ball.inter hK.isOpen_compl)
    (show (0 : ℂ) ∈ Metric.ball (0 : ℂ) 1 ∩ Kᶜ from ⟨by simp [Metric.mem_ball], h0K⟩)
    (norm_pos_iff.mp (by linarith only [q0]))
  rw [q0] at hqw
  have hwB : ‖w‖ < 1 := by simpa [Metric.mem_ball] using hw.1
  have hwS : w ∈ S := (cmp w hwB.le).trans_lt hqw
  obtain ⟨a, haU, haf⟩ := findroot hwS (po f hd) hwS (fun _ _ h => h)
  have ha : a ∈ f.roots := (mem_roots hmonic.ne_zero).mpr haf
  have h0 : (0 : ℂ) ∈ closure (U w) := by
    by_contra hn
    have hat : a ∈ T := Finset.mem_filter.mpr ⟨by simpa using ha, by simpa only [ueq haU] using hn⟩
    apply hw.2
    exact Set.mem_iUnion₂.mpr ⟨a, hat, by rw [ueq haU]; exact subset_closure (mem_connectedComponentIn hwS)⟩
  have inner : Metric.closedBall (0 : ℂ) (1 - r) ⊆ closure (U w) := by
    rcases lt_or_eq_of_le hr₁ with hr | hr
    · obtain ⟨v, hv, hv'⟩ := (mem_closure_iff.mp h0) _ Metric.isOpen_ball
        (Metric.mem_ball_self (sub_pos.mpr hr))
      have h := ballComp small hv
      rw [ueq hv'] at h
      simpa only [closure_ball _ (sub_pos.mpr hr).ne'] using closure_mono h
    · simpa [hr] using h0
  have outer : closure (U w) ⊆ Metric.closedBall (0 : ℂ) 1 := by
    intro y hy
    rw [Metric.mem_closedBall, dist_zero_right]
    by_cases h : y = 0
    · simp [h]
    have hp := norm_pos_iff.mpr h
    let c := (1 - r) / ‖y‖
    have hc : 0 ≤ c := div_nonneg (sub_nonneg.mpr hr₁) hp.le
    have he : c * ‖y‖ = 1 - r := div_mul_cancel₀ _ hp.ne'
    have hm : -(c • y) ∈ Metric.closedBall (0 : ℂ) (1 - r) := by
      simp [Metric.mem_closedBall, norm_smul, Real.norm_eq_abs, abs_of_nonneg hc, he]
    have d := boundDist hwS (inner hm) hy
    have e : -(c • y) - y = (-(c + 1)) • y := by rw [neg_smul, add_smul, one_smul] <;> abel
    rw [dist_eq_norm, e, norm_smul, Real.norm_eq_abs, abs_neg,
      abs_of_nonneg (by linarith : 0 ≤ c + 1), add_mul, he, one_mul] at d
    linarith
  have inside : U w ⊆ Metric.ball (0 : ℂ) 1 := by
    simpa [interior_closedBall] using interior_maximal (Set.Subset.trans subset_closure outer) (uopen w)
  obtain ⟨y, hy, he⟩ := findroot hwS qo hqw fun z hz h =>
    (cmp z (by simpa [Metric.mem_closedBall] using outer hz)).trans_lt h
  exact qnz y (by simpa [Metric.mem_ball] using inside hy) he

/--
If $1/2<r\leq \frac{\sqrt{5}-1}{2}$ then the component which contains $0$ must have
diameter $>1/r$.
-/
theorem erdos_1048.variants.diam_gt_inv_r (r : ℝ) (hr₀ : 1 / 2 < r)
    (hr₁ : r ≤ (Real.sqrt 5 - 1) / 2) (f : ℂ[X]) (hmonic : f.Monic) (hdeg : f.degree ≥ 1)
    (hroots : ∀ z ∈ f.roots, ‖z‖ ≤ r) :
    ENNReal.ofReal (1 / r) < Metric.ediam (connectedComponentIn (levelSet f) 0) := by
  classical
  let P (v : List ℂ) : ℂ[X] := (v.map (fun a => X - C a)).prod
  have pc (a : ℂ) (v : List ℂ) : P (a :: v) = (X - C a) * P v := by
    simp [P]
  have pm (v : List ℂ) : (P v).Monic := by
    induction v with
    | nil => simp [P]
    | cons a v ih =>
      rw [pc]
      exact (monic_X_sub_C a).mul ih
  have pd (v : List ℂ) : (P v).natDegree = v.length := by
    induction v with
    | nil => simp [P]
    | cons a v ih =>
      simp [pc, natDegree_mul (monic_X_sub_C a).ne_zero (pm v).ne_zero, ih, Nat.add_comm]
  have fac : ∀ n (p : ℂ[X]), p.natDegree = n → p.Monic → ∃ v, P v = p := by
    intro n
    induction n using Nat.strong_induction_on with
    | h n ih =>
      intro p hn hp
      by_cases h : n = 0
      · have hz := hn.trans h
        have hc : p.coeff 0 = 1 := by
          simpa only [Monic, leadingCoeff, hz] using hp
        exact ⟨[], (show P [] = C (p.coeff 0) by simp [P, hc]).trans
          (eq_C_of_natDegree_eq_zero hz).symm⟩
      · have hpn : p.degree ≠ 0 := by
          rw [degree_eq_natDegree hp.ne_zero, hn]
          exact_mod_cast h
        obtain ⟨a, ha⟩ := IsAlgClosed.exists_root p hpn
        obtain ⟨q, hq⟩ := dvd_iff_isRoot.mpr ha
        have hlead : (X - C a : ℂ[X]).leadingCoeff = 1 := monic_X_sub_C a
        have hm : q.Monic := by
          simpa only [Monic, hq, leadingCoeff_mul, hlead, one_mul] using hp
        rw [hq, natDegree_mul (monic_X_sub_C a).ne_zero hm.ne_zero, natDegree_X_sub_C] at hn
        obtain ⟨v, hv⟩ := ih q.natDegree (by omega) q rfl hm
        exact ⟨a :: v, by rw [pc, hv, ← hq]⟩
  have root (v : List ℂ) (a : ℂ) (ha : a ∈ v) : (P v).eval a = 0 := by
    induction v with
    | nil => simp at ha
    | cons b v ih =>
      rcases List.mem_cons.mp ha with h | h
      · subst b
        simp [pc]
      · simp [pc, ih h]
  obtain ⟨v, hv⟩ := fac _ f rfl hmonic
  have hn : 0 < v.length := by
    cases v with
    | nil => norm_num [← hv, P] at hdeg
    | cons a v => simp
  have rootsBound (a : ℂ) (ha : a ∈ v) : ‖a‖ ≤ r := by
    apply hroots a ((mem_roots hmonic.ne_zero).2 _)
    change f.eval a = 0
    rw [← hv]
    exact root v a ha
  have hr : 0 < r := by linarith
  have hr' : r < 2 / 3 := by
    nlinarith only [hr₁, Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 5),
      sq_nonneg (Real.sqrt 5 - 2)]
  have hr2 : r ^ 2 < 1 / 2 := by
    nlinarith only [mul_pos (sub_pos.mpr hr') (by linarith : 0 < 2 / 3 + r)]
  have ns (z : ℂ) : ‖z‖ ^ 2 = z.re ^ 2 + z.im ^ 2 := by
    rw [Complex.sq_norm, Complex.normSq_apply]
    ring
  have squares (l : List ℂ) (z : ℂ) (h : ∀ a ∈ l, ‖a‖ ≤ r) :
      (l.map (fun a => ‖z - a‖ ^ 2)).sum ≤
        (l.length : ℝ) * (‖z‖ ^ 2 + r ^ 2) - 2 * (z.re * l.sum.re + z.im * l.sum.im) := by
    induction l with
    | nil => simp
    | cons a l ih =>
      have hi := ih (fun b hb => h b (List.mem_cons_of_mem _ hb))
      have ha := (sq_le_sq₀ (norm_nonneg a) hr.le).2 (h a (by simp))
      have he : ‖z - a‖ ^ 2 = ‖z‖ ^ 2 + ‖a‖ ^ 2 - 2 * (z.re * a.re + z.im * a.im) := by
        simp only [ns, Complex.sub_re, Complex.sub_im]
        ring
      simp only [List.map_cons, List.sum_cons, List.length_cons, Nat.cast_succ,
        Complex.add_re, Complex.add_im]
      linarith only [hi, ha, he]
  have prodBound (l : List ℂ) (z : ℂ) :
      ‖(P l).eval z‖ ≤ Real.exp (((l.map (fun a => ‖z - a‖ ^ 2)).sum - l.length) / 2) := by
    induction l with
    | nil => simp [P]
    | cons a l ih =>
      have ha : ‖z - a‖ ≤ Real.exp ((‖z - a‖ ^ 2 - 1) / 2) := by
        nlinarith only [Real.add_one_le_exp ((‖z - a‖ ^ 2 - 1) / 2),
          sq_nonneg (‖z - a‖ - 1)]
      rw [pc, eval_mul, eval_sub, eval_X, eval_C, norm_mul]
      refine (mul_le_mul ha ih (norm_nonneg _) (Real.exp_pos _).le).trans_eq ?_
      rw [← Real.exp_add]
      congr 1
      simp <;> ring
  let c : ℂ := v.sum / v.length
  have hne : (v.length : ℂ) ≠ 0 := by exact_mod_cast hn.ne'
  have hc : v.sum = (v.length : ℂ) * c := by
    dsimp [c]
    field_simp [hne] <;> ring
  have hcr : v.sum.re = (v.length : ℝ) * c.re := by
    simpa [Complex.mul_re] using congrArg Complex.re hc
  have hci : v.sum.im = (v.length : ℝ) * c.im := by
    simpa [Complex.mul_im] using congrArg Complex.im hc
  let R := Real.sqrt (1 - r ^ 2 + ‖c‖ ^ 2)
  have hR : 0 ≤ R := Real.sqrt_nonneg _
  have hR2 : R ^ 2 = 1 - r ^ 2 + ‖c‖ ^ 2 :=
    Real.sq_sqrt (by nlinarith only [hr2, sq_nonneg ‖c‖])
  have ball : Metric.closedBall c R ⊆ levelSet f := by
    intro z hz
    have hd := (sq_le_sq₀ (norm_nonneg (z - c)) hR).2
      (show ‖z - c‖ ≤ R by simpa [Metric.mem_closedBall, dist_eq_norm] using hz)
    rw [hR2, ns (z - c), ns c, Complex.sub_re, Complex.sub_im] at hd
    have hq : ‖z‖ ^ 2 + r ^ 2 - 2 * (z.re * c.re + z.im * c.im) ≤ 1 := by
      rw [ns]
      nlinarith only [hd]
    have h := squares v z rootsBound
    rw [hcr, hci] at h
    change ‖f.eval z‖ ≤ 1
    rw [← hv, ← Real.exp_zero]
    apply (prodBound v z).trans (Real.exp_le_exp.mpr _)
    nlinarith only [h, mul_le_mul_of_nonneg_left hq (Nat.cast_nonneg v.length : (0 : ℝ) ≤ _)]
  have hzero : (0 : ℂ) ∈ Metric.closedBall c R := by
    rw [Metric.mem_closedBall, dist_zero_left]
    apply (sq_le_sq₀ (norm_nonneg c) hR).1
    linarith only [hR2, hr2]
  let K := connectedComponentIn (levelSet f) 0
  have bp : IsPreconnected (Metric.closedBall c R) := (convex_closedBall c R).isPreconnected
  have bK : Metric.closedBall c R ⊆ K := by
    apply bp.subset_connectedComponentIn <;> assumption
  by_contra! hd
  have distK (x y : ℂ) (hx : x ∈ K) (hy : y ∈ K) : ‖x - y‖ ≤ 1 / r := by
    apply (ENNReal.ofReal_le_ofReal_iff (by positivity : 0 ≤ 1 / r)).1
    simpa only [edist_dist, dist_eq_norm] using (Metric.edist_le_ediam_of_mem hx hy).trans hd
  have endpoint (u : ℝ) (hu : |u| ≤ R) : c + (u : ℂ) ∈ K := by
    apply bK
    simpa [Metric.mem_closedBall, dist_eq_norm, Complex.norm_real, Real.norm_eq_abs] using hu
  have diamR : 2 * R ≤ 1 / r := by
    have h := distK _ _ (endpoint R (by simp [abs_of_nonneg hR]))
      (endpoint (-R) (by simp [abs_of_nonneg hR]))
    have he : c + (R : ℂ) - (c + ((-R : ℝ) : ℂ)) = ((2 * R : ℝ) : ℂ) := by
      push_cast
      ring
    simpa only [he, Complex.norm_real, Real.norm_eq_abs,
      abs_of_nonneg (by positivity : 0 ≤ 2 * R)] using h
  let u : ℝ := 1 / (2 * r)
  have hu : 2 * r * u = 1 := by
    dsimp [u]
    field_simp [hr.ne']
  have hRu : R ≤ u := by
    apply (le_div_iff₀ (by positivity : 0 < 2 * r)).2
    linarith only [(le_div_iff₀ hr).1 diamR]
  have hru : r ≤ u :=
    (le_div_iff₀ (by positivity : 0 < 2 * r)).2 (by nlinarith only [hr2])
  have hcu : ‖c‖ ≤ u - r := by
    apply (sq_le_sq₀ (norm_nonneg c) (sub_nonneg.mpr hru)).1
    nlinarith only [hR2, hu, (sq_le_sq₀ hR (hR.trans hRu)).2 hRu]
  have cover : r + ‖c‖ ≤ R := by
    apply (sq_le_sq₀ (by positivity : 0 ≤ r + ‖c‖) hR).1
    nlinarith only [hR2, hu, mul_le_mul_of_nonneg_left hcu hr.le]
  have allK (z : ℂ) (hz : z ∈ levelSet f) : z ∈ K := by
    let g (t : ℝ) := c + (t : ℂ) * (z - c)
    let A := g '' Set.Icc 0 1
    have ap : IsPreconnected A := isPreconnected_Icc.image g (by dsimp [g]; fun_prop)
    have ac : c ∈ A := ⟨0, by norm_num, by simp [g]⟩
    have bc : c ∈ Metric.closedBall c R := Metric.mem_closedBall_self hR
    have ab : (Metric.closedBall c R ∩ A).Nonempty := ⟨c, bc, ac⟩
    have up : IsPreconnected (Metric.closedBall c R ∪ A) := by
      apply IsPreconnected.union <;> assumption
    have asub : A ⊆ levelSet f := by
      rintro _ ⟨t, ht, rfl⟩
      by_cases h : g t ∈ Metric.closedBall c R
      · exact ball h
      have ho : R < t * ‖z - c‖ := by
        simpa [Metric.mem_closedBall, dist_eq_norm, g, norm_mul, Complex.norm_real,
          Real.norm_eq_abs, abs_of_nonneg ht.1] using h
      have radial (a : ℂ) (ha : a ∈ v) : ‖g t - a‖ ≤ ‖z - a‖ := by
        have hca : ‖a - c‖ ≤ R :=
          (norm_sub_le a c).trans ((add_le_add (rootsBound a ha) (le_refl ‖c‖)).trans cover)
        have hq : ‖a - c‖ ^ 2 ≤ t * ‖z - c‖ ^ 2 := by
          have h₁ := (sq_le_sq₀ (norm_nonneg (a - c)) (mul_nonneg ht.1 (norm_nonneg _))).2
            (hca.trans ho.le)
          nlinarith only [h₁, mul_nonneg (mul_nonneg ht.1 (sub_nonneg.mpr ht.2))
            (sq_nonneg ‖z - c‖)]
        have he : ‖g t - a‖ ^ 2 = t * ‖z - a‖ ^ 2 +
            (1 - t) * (‖a - c‖ ^ 2 - t * ‖z - c‖ ^ 2) := by
          simp only [g, ns, Complex.add_re, Complex.add_im, Complex.sub_re, Complex.sub_im,
            Complex.mul_re, Complex.mul_im, Complex.ofReal_re, Complex.ofReal_im]
          ring
        apply (sq_le_sq₀ (norm_nonneg _) (norm_nonneg _)).1
        nlinarith only [he,
          mul_nonpos_of_nonneg_of_nonpos (sub_nonneg.mpr ht.2) (sub_nonpos.mpr hq),
          mul_nonneg (sub_nonneg.mpr ht.2) (sq_nonneg ‖z - a‖)]
      have mono (l : List ℂ) (hl : ∀ a ∈ l, ‖g t - a‖ ≤ ‖z - a‖) :
          ‖(P l).eval (g t)‖ ≤ ‖(P l).eval z‖ := by
        induction l with
        | nil => simp [P]
        | cons a l ih =>
          simp only [pc, eval_mul, eval_sub, eval_X, eval_C, norm_mul]
          exact mul_le_mul (hl a (by simp)) (ih (fun b hb => hl b (List.mem_cons_of_mem _ hb)))
            (norm_nonneg _) (norm_nonneg _)
      change ‖f.eval (g t)‖ ≤ 1
      exact (by simpa only [hv] using mono v radial : ‖f.eval (g t)‖ ≤ ‖f.eval z‖).trans hz
    have h0u : (0 : ℂ) ∈ Metric.closedBall c R ∪ A := Or.inl hzero
    have hus : Metric.closedBall c R ∪ A ⊆ levelSet f := Set.union_subset ball asub
    have sub : Metric.closedBall c R ∪ A ⊆ K := by
      apply up.subset_connectedComponentIn <;> assumption
    exact sub (Or.inr ⟨1, by norm_num, by simp [g]⟩)
  let e := 2 * r - 1
  have he : 0 < e := by dsimp [e]; linarith
  obtain ⟨m, hm⟩ := exists_nat_gt (2 / e ^ 2)
  have hbig := (div_lt_iff₀ (sq_pos_of_pos he)).1 hm
  have hmpos : 0 < m := by
    have hm' : (0 : ℝ) < (m : ℝ) :=
      (div_pos (by norm_num : (0 : ℝ) < 2) (sq_pos_of_pos he)).trans hm
    exact_mod_cast hm'
  let p := f ^ m
  let N := p.natDegree
  have hfd : f.natDegree = v.length := by rw [← hv, pd]
  have hN : N = f.natDegree * m := by simp [N, p, natDegree_pow, Nat.mul_comm]
  have hmN : m ≤ N := by
    rw [hN]
    simpa using Nat.mul_le_mul_right m (show 1 ≤ f.natDegree by omega)
  have hNp : 0 < N := by omega
  have low (b : ℂ) : (C b).natDegree < p.natDegree := by simpa [N] using hNp
  have mq (b : ℂ) : (p + C b).Monic := by
    unfold Monic leadingCoeff
    rw [natDegree_add_eq_left_of_natDegree_lt (low b), coeff_add,
      coeff_eq_zero_of_natDegree_lt (low b), add_zero]
    exact hmonic.pow m
  obtain ⟨s, hs⟩ := fac _ _ rfl (mq (-1))
  obtain ⟨t, ht⟩ := fac _ _ rfl (mq 1)
  have len (l : List ℂ) (b : ℂ) (h : P l = p + C b) : l.length = N := by
    rw [← pd l, h, natDegree_add_eq_left_of_natDegree_lt (low b)]
  have sl := len s _ hs
  have tl := len t _ ht
  have inside (l : List ℂ) (b : ℂ) (h : P l = p + C b) (hb : ‖b‖ = 1)
      (x : ℂ) (hx : x ∈ l) : x ∈ K := by
    apply allK
    have h₁ := root l x hx
    rw [h, eval_add, eval_C, show p = f ^ m from rfl, eval_pow] at h₁
    have h₂ : f.eval x ^ m = -b := by linear_combination h₁
    have h₃ : ‖f.eval x‖ ^ m = 1 := by simpa [norm_pow, hb] using congrArg norm h₂
    change ‖f.eval x‖ ≤ 1
    by_contra! h₄
    exact (one_lt_pow₀ h₄ hmpos.ne').ne' h₃
  let S (l : List ℂ) (k : ℕ) := (l.map (fun a => a ^ k)).sum
  let T (l : List ℂ) (k : ℕ) : ℂ[X] := List.rec (motive := fun _ : List ℂ => ℂ[X]) 0
    (fun a w acc => C (a ^ k) * P w + (X - C a) * acc) l
  have T0 (l : List ℂ) : T l 0 = (P l).derivative := by
    induction l with
    | nil => simp [T, P]
    | cons a l ih =>
      change C (a ^ 0) * P l + (X - C a) * T l 0 = _
      simp [pc, derivative_mul, ih]
  have Tn (l : List ℂ) (k : ℕ) : T l (k+1) = T l k * X - C (S l k) * P l := by
    induction l with
    | nil => simp [T, S, P]
    | cons a l ih =>
      change C (a ^ (k+1)) * P l + (X - C a) * T l (k+1) =
        (C (a ^ k) * P l + (X - C a) * T l k) * X - C (S (a :: l) k) * P (a :: l)
      rw [ih, pc, show S (a :: l) k = a ^ k + S l k by simp [S], pow_succ, map_mul, map_add]
      ring
  have xcoeff (q : ℂ[X]) (i : ℕ) : (X * q).coeff (i+1) = q.coeff i := by
    simp [coeff_X_mul]
  have Tv (l : List ℂ) (k i : ℕ) (hi : l.length ≤ i) : (T l k).coeff i = 0 := by
    induction l generalizing i with
    | nil => simp [T]
    | cons a l ih =>
      cases i with
      | zero => simp at hi
      | succ i =>
        have h : l.length ≤ i := by simpa using hi
        have hc₁ : (P l).coeff (i+1) = 0 :=
          coeff_eq_zero_of_natDegree_lt (by rw [pd]; omega)
        have hc₂ := ih i h
        have hc₃ := ih (i+1) (by omega)
        change (C (a ^ k) * P l + (X - C a) * T l k).coeff (i+1) = 0
        simp only [sub_mul, coeff_add, coeff_sub, coeff_C_mul, xcoeff, hc₁, hc₂, hc₃,
          mul_zero, sub_zero, add_zero]
  let H := P s * P t
  let D (k : ℕ) := T s k * P t - T t k * P s
  have rel : P t = P s + 2 := by rw [ht, hs]; simp <;> ring
  have d0 : D 0 = 2 * (P s).derivative := by
    simp only [D, T0, rel, derivative_add]
    simp <;> ring
  have dn (k : ℕ) : D (k+1) = D k * X - C (S s k - S t k) * H := by
    simp only [D, Tn, H, map_sub]
    ring
  have ch : H.coeff (N+N) = 1 := by
    have dh : H.natDegree = N+N := by
      simp only [H, natDegree_mul (pm s).ne_zero (pm t).ne_zero, pd, sl, tl]
    rw [← dh]
    exact (pm s).mul (pm t)
  have cd (k : ℕ) : (D k).coeff (N+N) = 0 := by
    have aux (a b : List ℂ) (ha : a.length = N) (hb : b.length = N) :
        (T a k * P b).coeff (N+N) = 0 := by
      rw [coeff_mul]
      apply Finset.sum_eq_zero
      rintro ⟨i, j⟩ hij
      have hij' : i + j = N+N := by simpa using hij
      by_cases hi : a.length ≤ i
      · simp [Tv a k i hi]
      · have hz : (P b).coeff j = 0 :=
          coeff_eq_zero_of_natDegree_lt (by rw [pd]; omega)
        simp [hz]
    simp only [D, coeff_sub, aux s t sl tl, aux t s tl sl, sub_self]
  have lead : (P s).coeff N = 1 := by
    simpa only [Monic, leadingCoeff, pd, sl] using pm s
  have shifted (q : ℂ[X]) (j d : ℕ) :
      (q * X ^ d).coeff (j+d) = q.coeff j := by
    induction d with
    | zero => simp
    | succ d ih =>
      rw [pow_succ, ← mul_assoc, mul_comm (q * X ^ d) X]
      change (X * (q * X ^ d)).coeff ((j+d)+1) = q.coeff j
      exact (xcoeff _ _).trans ih
  have dc (j : ℕ) : (2 * (P s).derivative).coeff j =
      2 * ((P s).coeff (j+1) * ((j+1 : ℕ) : ℂ)) := by
    simp only [two_mul, coeff_add, coeff_derivative, nsmul_eq_mul, Nat.succ_eq_add_one,
      Nat.cast_add, Nat.cast_one] <;> ring
  have derivCoeff (k : ℕ) (hk : k ≤ N) :
      (2 * (P s).derivative * X ^ (k+1)).coeff (N+N) =
        if k = N then 2 * (N : ℂ) else 0 := by
    let j := N+N-(k+1)
    have hj : N+N = j+(k+1) := by dsimp [j]; omega
    rw [hj, shifted (2 * (P s).derivative) j (k+1), dc j]
    by_cases hh : k = N
    · have hj' : j+1 = N := by dsimp [j]; omega
      simp only [if_pos hh, hj', lead, one_mul]
    · have hz : (P s).coeff (j+1) = 0 := coeff_eq_zero_of_natDegree_lt (by
        rw [pd, sl]
        dsimp [j]
        omega)
      simp only [if_neg hh, hz, zero_mul, mul_zero]
  have momentStep (k : ℕ) (hk : k ≤ N) (h : D k = 2 * (P s).derivative * X ^ k) :
      S s k - S t k = if k = N then 2 * (N : ℂ) else 0 := by
    have hc₁ := cd (k+1)
    rw [dn, h, mul_assoc, ← pow_succ, coeff_sub, coeff_C_mul, ch, mul_one,
      derivCoeff k hk] at hc₁
    exact (sub_eq_zero.mp hc₁).symm
  have dk (k : ℕ) (hk : k ≤ N) : D k = 2 * (P s).derivative * X ^ k := by
    induction k with
    | zero => simpa using d0
    | succ k ih =>
      have h := ih (by omega)
      have hz := momentStep k (by omega) h
      rw [if_neg (by omega : k ≠ N)] at hz
      rw [dn, hz, map_zero, zero_mul, sub_zero, h, pow_succ, mul_assoc]
  let ev (x : ℂ) : (ℂ → ℂ) →ₗ[ℂ] ℂ :=
    { toFun := fun g => g x, map_add' := fun _ _ => rfl, map_smul' := fun _ _ => rfl }
  let A (l : List ℂ) : (ℂ → ℂ) →ₗ[ℂ] ℂ := (l.map ev).sum
  let L := A s - A t
  have av (l : List ℂ) (g : ℂ → ℂ) : A l g = (l.map g).sum := by
    induction l with
    | nil => simp [A]
    | cons a l ih => simpa [A, ev] using congrArg (fun b : ℂ => g a + b) ih
  have lm (k : ℕ) (hk : k ≤ N) :
      L (fun x => x ^ k) = if k = N then 2 * (N : ℂ) else 0 := by
    simpa only [L, LinearMap.sub_apply, av, S] using momentStep k hk (dk k hk)
  have lb (g : ℂ → ℂ) (b : ℝ) (hg : ∀ x ∈ K, ‖g x‖ ≤ b) :
      ‖L g‖ ≤ (2 * (N : ℝ)) * b := by
    have aux (l : List ℂ) (h : ∀ x ∈ l, x ∈ K) : ‖A l g‖ ≤ (l.length : ℝ) * b := by
      rw [av]
      induction l with
      | nil => simp
      | cons a l ih =>
        simp only [List.map_cons, List.sum_cons, List.length_cons, Nat.cast_succ]
        calc
          _ ≤ _ := norm_add_le _ _
          _ ≤ b + (l.length : ℝ) * b := add_le_add (hg _ (h a (by simp)))
            (ih (fun x hx => h x (List.mem_cons_of_mem _ hx)))
          _ = _ := by ring
    have h₁ := aux s (inside s _ hs (by simp))
    have h₂ := aux t (inside t _ ht (by simp))
    rw [sl] at h₁
    rw [tl] at h₂
    change ‖A s g - A t g‖ ≤ _
    linarith only [norm_sub_le (A s g) (A t g), h₁, h₂]
  let B : (ℂ → ℂ → ℂ) →ₗ[ℂ] ℂ :=
    { toFun := fun g => L (fun x => L (g x))
      map_add' := by
        intro g h
        change L _ = L _ + L _
        rw [← L.map_add]
        apply congrArg L
        funext x
        exact L.map_add _ _
      map_smul' := by
        intro a g
        change L _ = a • L _
        rw [← L.map_smul]
        apply congrArg L
        funext x
        exact L.map_smul _ _ }
  let M := N+N
  let term (i : ℕ) (x y : ℂ) := ((M.choose i : ℂ) * (-1) ^ (M-i) * x ^ i) * y ^ (M-i)
  have expand : (fun x y : ℂ => (x-y)^M) = ∑ i ∈ Finset.range (M+1), term i := by
    funext x y
    simp only [Finset.sum_apply, term, sub_eq_add_neg, add_pow]
    apply Finset.sum_congr rfl
    intro i _
    rw [show -y = (-1 : ℂ) * y by ring, mul_pow]
    ring
  have mulL (a : ℂ) (g : ℂ → ℂ) : L (fun x => a * g x) = a * L g := L.map_smul a g
  have bt (i : ℕ) : B (term i) = (M.choose i : ℂ) * (-1) ^ (M-i) *
      L (fun x => x ^ i) * L (fun y => y ^ (M-i)) := by
    let a : ℂ := (M.choose i : ℂ) * (-1) ^ (M-i)
    let b := L (fun y => y ^ (M-i))
    change L (fun x => L (fun y => (a * x ^ i) * y ^ (M-i))) =
      a * L (fun x => x ^ i) * b
    calc
      _ = L (fun x => (a * x ^ i) * b) := by
        apply congrArg L
        funext x
        exact mulL (a * x ^ i) (fun y => y ^ (M-i))
      _ = L (fun x => (a * b) * x ^ i) := by
        apply congrArg L
        funext x
        ring
      _ = (a * b) * L (fun x => x ^ i) := mulL _ _
      _ = _ := by ring
  have bsum : B (fun x y : ℂ => (x-y)^M) = B (term N) := by
    rw [expand, map_sum]
    apply Finset.sum_eq_single N
    · intro i hi hne
      by_cases hil : i < N
      · simp only [bt, lm i hil.le, if_neg hil.ne, mul_zero, zero_mul]
      · have hmi : M-i < N := by dsimp [M]; omega
        simp only [bt, lm (M-i) hmi.le, if_neg hmi.ne, mul_zero]
    · intro hmem
      exact (hmem (Finset.mem_range.mpr (by dsimp [M]; omega))).elim
  have mid : M - N = N := by dsimp [M]; omega
  have bn : ‖B (fun x y : ℂ => (x-y)^M)‖ =
      (M.choose N : ℝ) * (2 * (N : ℝ)) * (2 * (N : ℝ)) := by
    rw [bsum, bt, mid]
    norm_num [lm N le_rfl, norm_mul, norm_pow] <;> ring
  have bbound : ‖B (fun x y : ℂ => (x-y)^M)‖ ≤
      (2 * (N : ℝ)) * ((2 * (N : ℝ)) * (1 / r)^M) := by
    change ‖L (fun x => L (fun y => (x-y)^M))‖ ≤ _
    apply lb
    intro x hx
    apply lb
    intro y hy
    rw [norm_pow]
    exact pow_le_pow_left₀ (norm_nonneg _) (distK x y hx hy) M
  rw [bn] at bbound
  have hNr : (0 : ℝ) < (N : ℝ) := by exact_mod_cast hNp
  have hweight : 0 < 2 * (N : ℝ) := mul_pos (by norm_num) hNr
  have small : (M.choose N : ℝ) ≤ (1 / r)^M := by
    by_contra! h
    nlinarith only [bbound, mul_pos (sub_pos.mpr h) (sq_pos_of_pos hweight)]
  have half : M / 2 = N := by dsimp [M]; omega
  have upperTerms : (2 : ℝ)^M ≤ ((M : ℝ) + 1) * (1 / r)^M := by
    calc
      (2 : ℝ)^M = ∑ i ∈ Finset.range (M+1), (M.choose i : ℝ) := by
        simpa only [show (1 : ℝ) + 1 = 2 by norm_num, one_pow, one_mul, mul_one] using
          (add_pow (1 : ℝ) 1 M)
      _ ≤ ∑ i ∈ Finset.range (M+1), (1 / r)^M := by
        apply Finset.sum_le_sum
        intro i hi
        have hiM := Finset.mem_range.mp hi
        have hci : M.choose i ≤ M.choose (M / 2) := by
          apply Nat.choose_le_middle <;> omega
        rw [half] at hci
        exact (show (M.choose i : ℝ) ≤ (M.choose N : ℝ) by exact_mod_cast hci).trans small
      _ = _ := by simp [nsmul_eq_mul]
  have upper : (2 * r)^M ≤ (M : ℝ) + 1 := by
    calc
      (2 * r)^M = (2 : ℝ)^M * r^M := mul_pow _ _ _
      _ ≤ (((M : ℝ) + 1) * (1 / r)^M) * r^M :=
        mul_le_mul_of_nonneg_right upperTerms (pow_nonneg hr.le M)
      _ = _ := by
        have hcancel : (1 / r) * r = 1 := by field_simp [hr.ne']
        rw [mul_assoc, ← mul_pow, hcancel, one_pow, mul_one]
  have bern (k : ℕ) : 1 + (k : ℝ) * e ≤ (1 + e)^k := by
    induction k with
    | zero => simp
    | succ k ih =>
      rw [Nat.cast_succ, pow_succ]
      calc
        _ ≤ (1 + (k : ℝ) * e) * (1 + e) := by
          nlinarith only [mul_nonneg (Nat.cast_nonneg k : (0 : ℝ) ≤ (k : ℝ)) (sq_nonneg e)]
        _ ≤ _ := mul_le_mul_of_nonneg_right ih (by linarith only [he])
  have hlarge : 2 < (N : ℝ) * e^2 :=
    hbig.trans_le (mul_le_mul_of_nonneg_right
      (show (m : ℝ) ≤ (N : ℝ) by exact_mod_cast hmN) (sq_nonneg e))
  have hNe : 0 ≤ (N : ℝ) * e := mul_nonneg hNr.le he.le
  have strictBound : (M : ℝ) + 1 < (1 + e)^M := by
    simp only [M, Nat.cast_add, pow_add]
    calc
      _ < (1 + (N : ℝ) * e) * (1 + (N : ℝ) * e) := by
        nlinarith only [mul_lt_mul_of_pos_left hlarge hNr, hNe]
      _ ≤ _ := mul_le_mul (bern N) (bern N) (by linarith only [hNe])
        (pow_nonneg (by linarith only [he] : 0 ≤ 1 + e) N)
  have hbase : 2 * r = 1 + e := by dsimp [e]; ring
  rw [hbase] at upper
  exact (not_lt_of_ge upper) strictBound

/--
If $\frac{\sqrt{5}-1}{2}\leq r\leq 1$ then the component which contains $0$ must have
diameter $>2-r^2$.
-/
theorem erdos_1048.variants.diam_gt_two_sub_sq (r : ℝ) (hr₀ : (Real.sqrt 5 - 1) / 2 ≤ r)
    (hr₁ : r ≤ 1) (f : ℂ[X]) (hmonic : f.Monic) (hdeg : f.degree ≥ 1)
    (hroots : ∀ z ∈ f.roots, ‖z‖ ≤ r) :
    ENNReal.ofReal (2 - r ^ 2) < Metric.ediam (connectedComponentIn (levelSet f) 0) := by
  classical
  have hr : 0 < r := by
    by_contra! h
    have h' : Real.sqrt 5 ≤ 1 := by linarith
    nlinarith only [mul_self_le_mul_self (Real.sqrt_nonneg 5) h',
      Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 5)]
  have hr2 : r ^ 2 ≤ 1 := by
    simpa using (sq_le_sq₀ hr.le (zero_le_one : (0 : ℝ) ≤ 1)).2 hr₁
  have index (m : Multiset ℂ) : ∃ (n : ℕ) (a : Fin n → ℂ), (∀ i, a i ∈ m) ∧
      (m.map (fun z => (X : ℂ[X]) - C z)).prod = ∏ i, (X - C (a i)) := by
    induction m using Multiset.induction_on with
    | empty => exact ⟨0, Fin.elim0, fun i => i.elim0, by simp⟩
    | cons z m ih =>
      obtain ⟨n, a, ha, he⟩ := ih
      refine ⟨n + 1, Fin.cons z a, ?_, by simp [Fin.prod_univ_succ, he]⟩
      intro i
      refine Fin.cases ?_ (fun j => ?_) i
      · simp
      · simp [ha j]
  obtain ⟨n, a, ham, he⟩ := index f.roots
  have ha (i : Fin n) := hroots _ (ham i)
  have hf : f = ∏ i, (X - C (a i)) := by
    apply Eq.trans _ he
    simpa [hmonic.leadingCoeff] using (IsAlgClosed.splits f).eq_prod_roots
  have hn : n ≠ 0 := by
    rintro rfl
    have h : f = 1 := by simpa using hf
    norm_num [h] at hdeg
  let q : ℂ[X] := ∏ i, (1 - C (star (a i)) * X)
  have ef (z : ℂ) : f.eval z = ∏ i, (z - a i) := by simp [hf, eval_prod]
  have eqv (z : ℂ) : q.eval z = ∏ i, (1 - star (a i) * z) := by simp [q, eval_prod]
  have q0 : q.eval 0 = 1 := by simp [eqv]
  have cmp {z : ℂ} (hz : ‖z‖ ≤ 1) : ‖f.eval z‖ ≤ ‖q.eval z‖ := by
    simp only [ef, eqv, norm_prod]
    apply prod_le_prod_real (fun _ _ => norm_nonneg _)
    intro i _
    have H : ‖1 - star (a i) * z‖ ^ 2 - ‖z - a i‖ ^ 2 =
        (1 - ‖a i‖ ^ 2) * (1 - ‖z‖ ^ 2) := by
      simp [Complex.sq_norm, Complex.normSq_apply, Complex.sub_re, Complex.sub_im,
        Complex.mul_re, Complex.mul_im, Complex.star_def] <;> ring
    apply (sq_le_sq₀ (norm_nonneg _) (norm_nonneg _)).1
    have hi := mul_self_le_mul_self (norm_nonneg _) ((ha i).trans hr₁)
    have hj := mul_self_le_mul_self (norm_nonneg _) hz
    linarith only [H, mul_nonneg (by nlinarith only [hi] : 0 ≤ 1 - ‖a i‖ ^ 2)
      (by nlinarith only [hj] : 0 ≤ 1 - ‖z‖ ^ 2)]
  have qnz {z : ℂ} (hz : ‖z‖ < 1) : q.eval z ≠ 0 := by
    rw [eqv]
    apply Finset.prod_ne_zero_iff.mpr
    intro i _
    apply sub_ne_zero.mpr
    intro h
    have H := congrArg (fun w : ℂ => ‖w‖) h
    simp only [norm_one, norm_mul, norm_star] at H
    linarith only [H, hz, mul_le_mul_of_nonneg_right ((ha i).trans hr₁) (norm_nonneg z)]
  let K := connectedComponentIn (levelSet f) 0
  have put {s : Set ℂ} (hs : IsPreconnected s) (h₀ : (0 : ℂ) ∈ s)
      (hsub : s ⊆ levelSet f) : s ⊆ K := by
    apply hs.subset_connectedComponentIn <;> assumption
  have h0 : (0 : ℂ) ∈ levelSet f := (cmp (z := 0) (by simp)).trans (by simp [q0])
  have hK0 : (0 : ℂ) ∈ K :=
    put isPreconnected_singleton (Set.mem_singleton 0) (Set.singleton_subset_iff.mpr h0) rfl
  have hKs : K ⊆ levelSet f := by apply connectedComponentIn_subset
  have hKp : IsPreconnected K := by apply isPreconnected_connectedComponentIn
  have near {z : ℂ} (hz : z ∈ K) (hlt : ‖f.eval z‖ < 1) : K ∈ nhds z := by
    have ho : IsOpen {w : ℂ | ‖f.eval w‖ < 1} := isOpen_lt (by fun_prop) continuous_const
    obtain ⟨d, hd, hs⟩ := Metric.isOpen_iff.mp ho z hlt
    have hzball : z ∈ Metric.ball z d := Metric.mem_ball_self hd
    have hp := (convex_ball z d).isPreconnected
    have hu : IsPreconnected (K ∪ Metric.ball z d) := by
      apply IsPreconnected.union <;> assumption
    apply Filter.mem_of_superset (Metric.ball_mem_nhds z hd)
    apply Set.subset_union_right.trans (put hu (Or.inl hK0) (Set.union_subset hKs ?_))
    exact fun w hw => (show ‖f.eval w‖ < 1 from hs hw).le
  have diam {z w : ℂ} (hz : z ∈ K) (hw : w ∈ K) (hd : 2 - r ^ 2 < dist z w) :
      ENNReal.ofReal (2 - r ^ 2) < Metric.ediam K := by
    refine lt_of_lt_of_le ?_ (Metric.edist_le_ediam_of_mem hz hw)
    rw [edist_dist]
    by_contra! h
    have H := ENNReal.toReal_mono ENNReal.ofReal_ne_top h
    rw [ENNReal.toReal_ofReal dist_nonneg, ENNReal.toReal_ofReal (by linarith : 0 ≤ 2 - r ^ 2)] at H
    exact hd.not_ge H
  by_cases hconst : q = 1
  · have hb : Metric.closedBall (0 : ℂ) 1 ⊆ K := by
      apply put (convex_closedBall _ _).isPreconnected (by simp)
      intro z hz
      exact (cmp (z := z) (by simpa [Metric.mem_closedBall] using hz)).trans (by simp [hconst])
    apply diam (z := 1) (w := -1) (hb (by simp)) (hb (by simp))
    have H : dist (1 : ℂ) (-1) = 2 := by norm_num [dist_eq_norm]
    linarith only [H, pow_pos hr 2]
  have descend (z : ℂ) (hz : q.eval z ≠ 0) (V : Set ℂ) (hV : V ∈ nhds z) :
      ∃ s : Set ℂ, IsPreconnected s ∧ z ∈ s ∧ s ⊆ V ∧
        (∀ w ∈ s, ‖q.eval w‖ ≤ ‖q.eval z‖) ∧ ∃ w ∈ s, ‖q.eval w‖ < ‖q.eval z‖ := by
    have factor (m : ℕ) : ∀ p : ℂ[X], p.natDegree = m → p ≠ 0 →
        ∃ (k : ℕ) (g : ℂ[X]), g.eval z ≠ 0 ∧ p = (X - C z) ^ k * g := by
      induction m using Nat.strong_induction_on with
      | h m ih =>
        intro p hm hp
        by_cases h : p.eval z = 0
        · obtain ⟨b, hb⟩ := dvd_iff_isRoot.mpr (show p.IsRoot z from h)
          have hb0 : b ≠ 0 := fun hh => hp (by simp [hb, hh])
          have hd : b.natDegree < m := by
            rw [← hm, hb, natDegree_mul (X_sub_C_ne_zero z) hb0, natDegree_X_sub_C]
            omega
          obtain ⟨k, g, hg, heq⟩ := ih _ hd b rfl hb0
          exact ⟨k + 1, g, hg, by simp [hb, heq, pow_succ', mul_assoc]⟩
        · exact ⟨0, p, h, by simp⟩
    have hp : q - C (q.eval z) ≠ 0 := by
      intro h
      have e := sub_eq_zero.mp h
      have e₀ : (1 : ℂ) = q.eval z := by
        simpa [q0] using congrArg (fun p : ℂ[X] => p.eval 0) e
      exact hconst (e.trans (by simp [← e₀]))
    obtain ⟨k, g, hg, e⟩ := factor _ _ rfl hp
    have hk : k ≠ 0 := by
      intro h
      exact hg (by simpa [h] using (congrArg (fun p : ℂ[X] => p.eval z) e).symm)
    have hk' : (k : ℂ) ≠ 0 := by exact_mod_cast hk
    let v := Complex.exp (Complex.log (-q.eval z / g.eval z) / (k : ℂ))
    have hv : v ^ k * g.eval z = -q.eval z := by
      dsimp only [v]
      rw [← Complex.exp_nat_mul, show (k : ℂ) * (Complex.log (-q.eval z / g.eval z) / k) =
        Complex.log (-q.eval z / g.eval z) by field_simp,
        Complex.exp_log (div_ne_zero (neg_ne_zero.mpr hz) hg), div_mul_cancel₀ _ hg]
    let γ : ℝ → ℂ := fun t => z + (t : ℂ) * v
    have hγ : Continuous γ := by dsimp [γ]; fun_prop
    have h₁ : ∀ᶠ t : ℝ in nhds 0, γ t ∈ V :=
      (show Filter.Tendsto γ (nhds 0) (nhds (γ 0)) from hγ.continuousAt).eventually
        (show ∀ᶠ w in nhds (γ 0), w ∈ V by simpa [γ] using hV)
    have ho : IsOpen {t : ℝ | ‖v ^ k * g.eval (γ t) + q.eval z‖ < ‖q.eval z‖} :=
      isOpen_lt (by dsimp [γ]; fun_prop) continuous_const
    obtain ⟨δ, hδ, hball⟩ := Metric.mem_nhds_iff.mp
      (h₁.and (ho.mem_nhds (by simpa [γ, hv] using norm_pos_iff.mpr hz)))
    let d := min (δ / 2) (1 / 2 : ℝ)
    have hd : 0 < d := lt_min (by linarith) (by norm_num)
    have hdδ : d < δ := (min_le_left _ _).trans_lt (by linarith)
    have hd1 : d ≤ 1 := (min_le_right _ _).trans (by norm_num)
    have H {t : ℝ} (ht : t ∈ Set.Icc 0 d) :
        γ t ∈ V ∧ ‖v ^ k * g.eval (γ t) + q.eval z‖ < ‖q.eval z‖ := by
      apply hball
      simpa [Metric.mem_ball, Real.dist_eq, abs_of_nonneg ht.1] using ht.2.trans_lt hdδ
    have dec {t : ℝ} (ht : t ∈ Set.Icc 0 d) (ht' : 0 < t) : ‖q.eval (γ t)‖ < ‖q.eval z‖ := by
      have E : q.eval (γ t) - q.eval z = (t : ℂ) ^ k * (v ^ k * g.eval (γ t)) := by
        simpa [γ, mul_pow, mul_assoc] using congrArg (fun p : ℂ[X] => p.eval (γ t)) e
      have E' : q.eval (γ t) = ((1 - t ^ k : ℝ) : ℂ) * q.eval z +
          ((t ^ k : ℝ) : ℂ) * (v ^ k * g.eval (γ t) + q.eval z) := by
        push_cast
        linear_combination E
      have ht₀ := pow_pos ht' k
      have ht₁ : t ^ k ≤ 1 := pow_le_one₀ ht.1 (ht.2.trans hd1)
      rw [E']
      apply lt_of_le_of_lt (norm_add_le _ _)
      simp only [norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg ht₀.le,
        abs_of_nonneg (sub_nonneg.mpr ht₁)]
      nlinarith only [mul_lt_mul_of_pos_left (H ht).2 ht₀]
    refine ⟨γ '' Set.Icc 0 d, isPreconnected_Icc.image _ hγ.continuousOn,
      ⟨0, ⟨le_rfl, hd.le⟩, by simp [γ]⟩, ?_, ?_, γ d, ⟨d, ⟨hd.le, le_rfl⟩, rfl⟩,
      dec ⟨hd.le, le_rfl⟩ hd⟩
    · rintro _ ⟨t, ht, rfl⟩
      exact (H ht).1
    · rintro _ ⟨t, ht, rfl⟩
      rcases eq_or_lt_of_le ht.1 with h | h
      · simp [← h, γ]
      · exact (dec ht h).le
  obtain ⟨x, hx, hx₁⟩ : ∃ x ∈ K, 1 < ‖x‖ := by
    by_contra! hb
    have hcl : IsClosed (levelSet f) := isClosed_le (by fun_prop) continuous_const
    have hc : closure K = K :=
      Set.Subset.antisymm (put hKp.closure (subset_closure hK0) (closure_minimal hKs hcl)) subset_closure
    have hKc : IsClosed K := hc ▸ isClosed_closure
    have hKb : K ⊆ Metric.closedBall (0 : ℂ) 1 := fun z hz => by
      simpa [Metric.mem_closedBall] using hb z hz
    have hcomp := (isCompact_closedBall (0 : ℂ) 1).of_isClosed_subset hKc hKb
    obtain ⟨z, hz, hm⟩ := hcomp.exists_isMinOn ⟨0, hK0⟩
      (show ContinuousOn (fun w => ‖q.eval w‖) K by fun_prop)
    obtain ⟨s, hs, hs0, hsV, hsq, b, hbs, hbl⟩ :=
      descend 0 (by simp [q0]) _ (Metric.ball_mem_nhds (0 : ℂ) (by norm_num : (0 : ℝ) < 1))
    have hsS : s ⊆ levelSet f := by
      intro w hw
      have hw' : ‖w‖ < 1 := by simpa [Metric.mem_ball] using hsV hw
      exact (cmp hw'.le).trans (by simpa [q0] using hsq w hw)
    have hmin (w : ℂ) (hw : w ∈ K) : ‖q.eval z‖ ≤ ‖q.eval w‖ := by
      apply hm
      exact hw
    have hl : ‖q.eval z‖ < 1 := (hmin b (put hs hs0 hsS hbs)).trans_lt (by simpa [q0] using hbl)
    have hnear := near hz ((cmp (hb z hz)).trans_lt hl)
    have hz₁ : ‖z‖ < 1 := by
      by_contra! hnz
      have heq := le_antisymm (hb z hz) hnz
      obtain ⟨d, hd, hds⟩ := Metric.mem_nhds_iff.mp hnear
      have hdhalf : 0 < d / 2 := by linarith only [hd]
      have hdiff : (1 + d / 2 : ℝ) • z - z = (d / 2) • z := by
        rw [add_smul, one_smul]
        abel
      have hy : (1 + d / 2 : ℝ) • z ∈ Metric.ball z d := by
        rw [Metric.mem_ball, dist_eq_norm, hdiff, norm_smul, Real.norm_eq_abs,
          abs_of_pos hdhalf, heq, mul_one]
        linarith only [hd]
      have hh : ‖(1 + d / 2 : ℝ) • z‖ ≤ 1 := hb _ (hds hy)
      have hpos : 0 < 1 + d / 2 := by linarith only [hdhalf]
      rw [norm_smul, Real.norm_eq_abs, abs_of_pos hpos, heq, mul_one] at hh
      linarith only [hh, hdhalf]
    obtain ⟨t, _, _, ht, _, w, hw, hw'⟩ := descend z (qnz hz₁) K hnear
    exact hw'.not_ge (hmin w (ht hw))
  let u : ℂ := x / (‖x‖ : ℂ)
  let P : ℝ → ℂ := fun t => (t : ℂ) * u
  have hnₓ : ‖x‖ ≠ 0 := by linarith
  have hu : ‖u‖ = 1 := by simp [u, norm_div, Complex.norm_real, Real.norm_eq_abs, hnₓ]
  have hxP : P ‖x‖ = x := by
    have h : (‖x‖ : ℂ) ≠ 0 := by exact_mod_cast hnₓ
    dsimp [P, u]
    field_simp [h] <;> ring
  have dP (t b : ℝ) : dist (P t) (P b) = |t - b| := by
    simp only [P, dist_eq_norm, ← sub_mul, ← Complex.ofReal_sub, norm_mul, hu,
      Complex.norm_real, Real.norm_eq_abs, mul_one]
  let v (i : Fin n) := u.re * (a i).re + u.im * (a i).im
  let s := (∑ i, v i) / (n : ℝ)
  let R := Real.sqrt (1 - r ^ 2 + s ^ 2)
  have hs : ∑ i, v i = (n : ℝ) * s := by
    have h : (n : ℝ) ≠ 0 := by exact_mod_cast hn
    dsimp only [s]
    field_simp [h]
  have hR : 0 ≤ R := Real.sqrt_nonneg _
  have hR2 : R ^ 2 = 1 - r ^ 2 + s ^ 2 := Real.sq_sqrt (by linarith only [hr2, sq_nonneg s])
  have quad (t : ℝ) : t ∈ Set.Icc (s - R) (s + R) ↔ t ^ 2 - 2 * t * s + r ^ 2 ≤ 1 := by
    constructor
    · rintro ⟨hl, hu'⟩
      nlinarith only [hR2, mul_nonneg (sub_nonneg.mpr hl) (sub_nonneg.mpr hu')]
    · intro h
      have H : |t - s| ≤ R := (sq_le_sq₀ (abs_nonneg _) hR).1 (by
        rw [sq_abs]; nlinarith only [h, hR2])
      obtain ⟨hl, hu'⟩ := abs_le.mp H
      constructor <;> linarith
  have hI : P '' Set.Icc (s - R) (s + R) ⊆ K := by
    apply put (isPreconnected_Icc.image P (by dsimp [P]; fun_prop))
      ⟨0, (quad 0).2 (by simpa using hr2), by simp [P]⟩
    rintro _ ⟨t, ht, rfl⟩
    let A := (t ^ 2 + r ^ 2 - 1) / 2
    have H (i : Fin n) : ‖P t - a i‖ ≤ Real.exp (A - t * v i) := by
      have E : ‖P t - a i‖ ^ 2 = t ^ 2 * ‖u‖ ^ 2 - 2 * t * v i + ‖a i‖ ^ 2 := by
        simp [P, v, Complex.sq_norm, Complex.normSq_apply, Complex.sub_re, Complex.sub_im,
          Complex.mul_re, Complex.mul_im] <;> ring
      rw [hu] at E
      dsimp only [A]
      nlinarith only [E, (sq_le_sq₀ (norm_nonneg _) hr.le).2 (ha i),
        sq_nonneg (‖P t - a i‖ - 1), Real.add_one_le_exp ((t ^ 2 + r ^ 2 - 1) / 2 - t * v i)]
    have hsum : (∑ i, (A - t * v i)) ≤ 0 := by
      rw [Finset.sum_sub_distrib, ← Finset.mul_sum, hs]
      simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, A]
      nlinarith only [mul_nonpos_of_nonneg_of_nonpos (Nat.cast_nonneg n : (0 : ℝ) ≤ n)
        (sub_nonpos.mpr ((quad t).1 ht))]
    change ‖f.eval (P t)‖ ≤ 1
    rw [ef, norm_prod]
    calc
      _ ≤ ∏ i, Real.exp (A - t * v i) :=
        prod_le_prod_real (fun _ _ => norm_nonneg _) (fun i _ => H i)
      _ ≤ 1 := by rw [← Real.exp_sum]; simpa using Real.exp_le_exp.mpr hsum
  have mem (t : ℝ) (ht : t ∈ Set.Icc (s - R) (s + R)) : P t ∈ K := hI ⟨t, ht, rfl⟩
  by_cases h : s ≤ r ^ 2 / 2
  · have ht := (quad (r ^ 2 - 1)).2 (by
      nlinarith only [mul_nonneg (sub_nonneg.mpr hr2) (sub_nonneg.mpr h)])
    apply diam hx (mem _ ht)
    rw [← hxP, dP, abs_of_nonneg (by linarith only [hx₁, hr2])]
    linarith only [hx₁]
  · have h' : r ^ 2 / 2 < s := lt_of_not_ge h
    have hc : 0 ≤ r ^ 2 / 2 := div_nonneg (sq_nonneg r) (by norm_num)
    have hp : 0 < s + r ^ 2 / 2 := by linarith only [h', hc]
    have hrad : 1 - r ^ 2 / 2 < R := by
      by_contra! hle
      have hbound : 0 ≤ 1 - r ^ 2 / 2 := by linarith only [hr2]
      have H := (sq_le_sq₀ hR hbound).2 hle
      nlinarith only [H, hR2, mul_pos (sub_pos.mpr h') hp]
    have hle : s - R ≤ s + R := by linarith only [hR]
    apply diam (mem _ ⟨hle, le_rfl⟩) (mem _ ⟨le_rfl, hle⟩)
    rw [dP, abs_of_nonneg (by linarith only [hR])]
    linarith only [hrad]

end Erdos1048
