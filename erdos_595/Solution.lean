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
# Erdős Problem 595

*References:*
- [erdosproblems.com/595](https://www.erdosproblems.com/595)
- [Er87] Erdős, Paul, Problems and results on set systems and hypergraphs. Extremal problems
  for finite sets (Visegrád, 1991), Bolyai Soc. Math. Stud. (1994), 217-227.
- [Fo70] Folkman, Jon, Graphs with monochromatic complete subgraphs in every edge coloring.
  SIAM J. Appl. Math. (1970), 19:340-345.
- [NeRo75] Nešetřil, Jaroslav and Rödl, Vojtěch, Type theory of partition problems of graphs.
  Recent advances in graph theory (Proc. Second Czechoslovak Sympos., Prague, 1974),
  Academia, Prague (1975), 405-412.
-/

@[expose] public section

open SimpleGraph Set

namespace Erdos595

def IsCountableUnionOfTriangleFree {V : Type*} (G : SimpleGraph V) : Prop :=
  ∃ H : ℕ → SimpleGraph V, (∀ i, (H i).CliqueFree 3) ∧ G = ⨆ i, H i

/-
## Variants and partial results
-/

/--
**Folkman–Nešetřil–Rödl (finite version) [Fo70, NeRo75]**: For every `n ≥ 1`, there exists a
graph `G` (on a finite vertex set) that contains no $K_4$ and whose edges cannot be covered by
`n` triangle-free graphs.

More precisely: for every `n : ℕ` with `1 ≤ n`, there exist a finite type `V` and a graph
`G : SimpleGraph V` with:
1. `G.CliqueFree 4` (no $K_4$), and
2. For every family `H : Fin n → SimpleGraph V` of triangle-free graphs, `G ≠ ⨆ i, H i`.

This is the finite analogue of Problem 595. The proofs of Folkman [Fo70] and Nešetřil–Rödl
[NeRo75] give different explicit constructions.
-/
theorem erdos_595.variants.folkman_finite :
    ∀ n : ℕ, 1 ≤ n →
    ∃ (V : Type*) (_ : Fintype V) (G : SimpleGraph V),
      G.CliqueFree 4 ∧
      ∀ (H : Fin n → SimpleGraph V), (∀ i, (H i).CliqueFree 3) → G ≠ ⨆ i, H i := by
  -- Folkman [Fo70] and Nešetřil–Rödl [NeRo75]: explicit construction exists.
  classical
  intro n hn
  letI : NeZero n := ⟨by omega⟩
  have line (A : Type) [Fintype A] :
      ∃ (I : Type) (_ : Fintype I), ∀ C : (I → A) → Fin n,
        ∃ (w : I → Option A) (j : I) (k : Fin n),
          w j = none ∧ ∀ x, C (fun i => (w i).getD x) = k := by
    by_cases ha : Nonempty A
    · letI : Inhabited A := ⟨Classical.choice ha⟩
      obtain ⟨I, inst, hI⟩ := Combinatorics.Line.exists_mono_in_high_dimension A (Fin n)
      letI := inst
      refine ⟨I, Fintype.ofFinite I, fun C => ?_⟩
      obtain ⟨l, k, hk⟩ := hI C
      have evalLine (x : A) :
          (l : A → I → A) x = fun i => (l.idxFun i).getD x := by
        rcases l with ⟨w, hw⟩
        funext i
        with_unfolding_all
          conv_lhs => whnf
        cases h : w i <;> simp [h, Option.getD]
      obtain ⟨j, hj⟩ := l.proper
      refine ⟨l.idxFun, j, k, hj, ?_⟩
      intro x
      rw [← evalLine x, hk x]
    · exact ⟨Unit, inferInstance, fun _ =>
        ⟨fun _ => none, (), 0, rfl, fun x => (ha ⟨x⟩).elim⟩⟩
  let Tri {X : Type} (G : SimpleGraph X) (C : X → X → Fin n) : Prop :=
    ∃ x y z, G.Adj x y ∧ G.Adj x z ∧ G.Adj y z ∧
      C x y = C x z ∧ C x y = C y z
  have ram (m : ℕ) : ∃ (T : Type) (_ : Fintype T) (_ : Nonempty T),
      ∀ (s : Finset (Fin n)) (C : T → T → Fin n), s.card ≤ m →
        (∀ x y, x ≠ y → C x y ∈ s) → Tri ⊤ C := by
    induction m with
    | zero =>
      refine ⟨Bool, inferInstance, ⟨false⟩, ?_⟩
      intro s C hs hc
      have h : s = ∅ := Finset.card_eq_zero.mp (by omega)
      exfalso
      simpa [h] using hc false true (by decide)
    | succ m ih =>
      obtain ⟨T, iT, nt, hr⟩ := ih
      letI := iT
      obtain ⟨I, iI, hI⟩ := line T
      letI := iI
      refine ⟨Option (I → T), inferInstance, ⟨none⟩, ?_⟩
      intro s C hs hc
      obtain ⟨w, j, k, hj, hw⟩ := hI (fun u => C none (some u))
      let e (x : T) : Option (I → T) := some (fun i => (w i).getD x)
      have he : Function.Injective e := by
        intro x y h
        simpa [hj] using congrFun (Option.some.inj h) j
      by_cases h : ∃ x y : T, x ≠ y ∧ C (e x) (e y) = k
      · obtain ⟨x, y, hxy, hcol⟩ := h
        exact ⟨none, e x, e y, by simp [top_adj, e], by simp [top_adj, e], he.ne hxy,
          (hw x).trans (hw y).symm, (hw x).trans hcol.symm⟩
      · have hk : k ∈ s := by
          rw [← hw (Classical.choice nt)]
          exact hc _ _ (by simp)
        obtain ⟨x, y, z, hxy, hxz, hyz, h₁, h₂⟩ :=
          hr (s.erase k) (fun x y => C (e x) (e y))
            (by rw [Finset.card_erase_of_mem hk]; omega)
            (fun x y hxy => Finset.mem_erase.mpr
              ⟨fun hh => h ⟨x, y, hxy, hh⟩, hc _ _ (he.ne hxy)⟩)
        exact ⟨e x, e y, e z, he.ne hxy, he.ne hxz, he.ne hyz, h₁, h₂⟩
  obtain ⟨T, iT, _, hT⟩ := ram n
  letI := iT
  let Free {X : Type} (G : SimpleGraph X) : Prop :=
    ∀ v : Fin 4 → X, (∀ i j, i ≠ j → G.Adj (v i) (v j)) → False
  -- Outside s the edge colour depends only on the ordered pair of parts.
  let P (s : Finset (T × T)) : Prop :=
    ∃ (X : Type) (_ : Fintype X) (p : X → T) (G : SimpleGraph X),
      Free G ∧ (∀ x y, G.Adj x y → p x ≠ p y) ∧
      ∀ (C : X → X → Fin n) (k : T × T → Fin n),
        (∀ x y, G.Adj x y → (p x, p y) ∉ s → C x y = k (p x, p y)) → Tri G C
  have build (s : Finset (T × T)) : P s := by
    induction s using Finset.induction_on with
    | empty =>
      let G : SimpleGraph (Fin 3 × T) :=
        (⊤ : SimpleGraph (Fin 3)).comap Prod.fst ⊓ (⊤ : SimpleGraph T).comap Prod.snd
      refine ⟨Fin 3 × T, inferInstance, Prod.snd, G, ?_, fun _ _ h => h.2, ?_⟩
      · intro v hv
        have hi : Function.Injective (fun i => (v i).1) := by
          intro i j h
          by_contra hij
          exact (hv i j hij).1 h
        have hle : 4 ≤ 3 := by
          simpa only [Fintype.card_fin] using Fintype.card_le_of_injective _ hi
        omega
      · intro C k hc
        obtain ⟨x, y, z, hxy, hxz, hyz, h₁, h₂⟩ :=
          hT Finset.univ (fun a b => k (a, b)) (by simp) (by simp)
        let u : Fin 3 × T := (0, x)
        let v : Fin 3 × T := (1, y)
        let w : Fin 3 × T := (2, z)
        have uv : G.Adj u v := ⟨(by decide : (0 : Fin 3) ≠ 1), hxy⟩
        have uw : G.Adj u w := ⟨(by decide : (0 : Fin 3) ≠ 2), hxz⟩
        have vw : G.Adj v w := ⟨(by decide : (1 : Fin 3) ≠ 2), hyz⟩
        have h := hc u v uv (by simp)
        exact ⟨u, v, w, uv, uw, vw, h.trans (h₁.trans (hc u w uw (by simp)).symm),
          h.trans (h₂.trans (hc v w vw (by simp)).symm)⟩
    | @insert ab s _ ih =>
      obtain ⟨a, b⟩ := ab
      obtain ⟨X, iX, p, G, h4, hp, hr⟩ := ih
      letI := iX
      let A := {e : X × X // G.Adj e.1 e.2}
      obtain ⟨I, iI, hI⟩ := line A
      letI := iI
      let W := T × Option I × (I → X)
      let D (u : W) (i : I) := u.2.1 = none ∨ u.2.1 = some i
      let B : SimpleGraph W := {
        Adj := fun u v => u.1 ≠ v.1 ∧ (∃ i, D u i ∧ D v i) ∧
          ∀ i, D u i → D v i → G.Adj (u.2.2 i) (v.2.2 i)
        symm := by
          repeat' constructor
          rintro u v ⟨h, ⟨i, hu, hv⟩, e⟩
          exact ⟨h.symm, ⟨i, hv, hu⟩, fun j hv hu => (e j hu hv).symm⟩
        loopless := by
          repeat' constructor
          exact fun u h => h.1 rfl }
      refine ⟨W, inferInstance, Prod.fst, B, ?_, fun _ _ h => h.1, ?_⟩
      · intro v hv
        obtain ⟨j, hj⟩ : ∃ j, ∀ t, D (v t) j := by
          by_cases hm : ∃ t j, (v t).2.1 = some j
          · obtain ⟨t, j, ht⟩ := hm
            refine ⟨j, fun l => ?_⟩
            by_cases h : t = l
            · subst l
              exact Or.inr ht
            obtain ⟨i, hi, hl⟩ := (hv t l h).2.1
            have hji : j = i := by simpa [D, ht] using hi
            simpa only [hji] using hl
          · obtain ⟨j, _, _⟩ := (hv 0 1 (by decide)).2.1
            refine ⟨j, fun t => Or.inl ?_⟩
            cases ht : (v t).2.1 with
            | none => rfl
            | some i => exact (hm ⟨t, i, ht⟩).elim
        exact h4 (fun t => (v t).2.2 j)
          (fun i l hil => (hv i l hil).2.2 j (hj i) (hj l))
      · intro C k hc
        let L (z : I → A) : W := (a, none, fun i => (z i).1.1)
        let R (z : I → A) : W := (b, none, fun i => (z i).1.2)
        obtain ⟨w, j, q, hj, hq⟩ := hI (fun z => C (L z) (R z))
        let val (x : X) (i : I) : X :=
          match w i with
          | none => x
          | some e => if p x = a then e.1.1 else e.1.2
        let f (x : X) : W :=
          (p x, if p x = a ∨ p x = b then none else some j, val x)
        have dj (x : X) : D (f x) j := by
          by_cases h : p x = a ∨ p x = b <;> simp [D, f, h]
        have hf (x y : X) (h : G.Adj x y) : B.Adj (f x) (f y) := by
          refine ⟨hp x y h, ⟨j, dj x, dj y⟩, ?_⟩
          intro i hx hy
          change G.Adj (val x i) (val y i)
          by_cases hij : i = j
          · subst i
            simpa [val, hj] using h
          have side (u : X) (hu : D (f u) i) : p u = a ∨ p u = b := by
            by_contra hout
            simpa [D, f, hout, Ne.symm hij] using hu
          cases hi : w i with
          | none => simpa [val, hi] using h
          | some e =>
            have hne := hp x y h
            rcases side x hx with hxa | hxb
            · have hya : p y ≠ a := fun hh => hne (hxa.trans hh.symm)
              simpa [val, hi, hxa, hya] using e.2
            · rcases side y hy with hya | hyb
              · have hxa : p x ≠ a := fun hh => hne (hh.trans hya.symm)
                simpa [val, hi, hxa, hya] using e.2.symm
              · exact (hne (hxb.trans hyb.symm)).elim
        let k' (t : T × T) := if t = (a, b) then q else k t
        have pull (x y : X) (hxy : G.Adj x y) (hs : (p x, p y) ∉ s) :
            C (f x) (f y) = k' (p x, p y) := by
          by_cases h : (p x, p y) = (a, b)
          · have hx : p x = a := congrArg Prod.fst h
            have hy : p y = b := congrArg Prod.snd h
            have hya : p y ≠ a := fun hh => hp x y hxy (hx.trans hh.symm)
            let e : A := ⟨(x, y), hxy⟩
            let z (i : I) := (w i).getD e
            have hl : f x = L z := by
              refine Prod.ext hx (Prod.ext ?_ (funext fun i => ?_))
              · simp [f, L, hx]
              · cases hi : w i <;> simp [f, L, val, z, e, hi, hx]
            have hr' : f y = R z := by
              refine Prod.ext hy (Prod.ext ?_ (funext fun i => ?_))
              · simp [f, R, hy]
              · cases hi : w i <;> simp [f, R, val, z, e, hi, hya]
            rw [show k' (p x, p y) = q from if_pos h, hl, hr']
            exact hq e
          · rw [show k' (p x, p y) = k (p x, p y) from if_neg h]
            exact hc (f x) (f y) (hf x y hxy) (fun hm => (Finset.mem_insert.mp hm).elim h hs)
        obtain ⟨x, y, z, hxy, hxz, hyz, h₁, h₂⟩ :=
          hr (fun x y => C (f x) (f y)) k' pull
        exact ⟨f x, f y, f z, hf _ _ hxy, hf _ _ hxz, hf _ _ hyz, h₁, h₂⟩
  obtain ⟨X, iX, _, G, h4, _, hr⟩ := build Finset.univ
  letI := iX
  refine ⟨ULift X, inferInstance, G.comap ULift.down, ?_, ?_⟩
  · intro s hs
    rcases hs with ⟨hs₁, hs₂⟩
    have hcl : (G.comap ULift.down).IsClique (s : Set _) := by assumption
    have hcard : s.card = 4 := by omega
    let v : Fin 4 ≃ ↥s := Fintype.equivOfCardEq (by simpa using hcard.symm)
    refine h4 (fun i => (v i).1.down) (fun i j hij => ?_)
    exact hcl (v i).2 (v j).2 (fun h => hij (v.injective (Subtype.ext h)))
  · intro H hH he
    have cov (x y : X) (h : G.Adj x y) : ∃ i, (H i).Adj (.up x) (.up y) := by
      rw [← iSup_adj, ← he]
      exact h
    let C (x y : X) : Fin n := if h : G.Adj x y then (cov x y h).choose else 0
    have cc (x y : X) (h : G.Adj x y) : (H (C x y)).Adj (.up x) (.up y) := by
      simpa [C, h] using (cov x y h).choose_spec
    obtain ⟨x, y, z, xy, xz, yz, h₁, h₂⟩ := hr C (fun _ => 0) (by simp)
    have hab := cc x y xy
    have hac := cc x z xz
    have hbc := cc y z yz
    rw [← h₁] at hac
    rw [← h₂] at hbc
    apply hH (C x y) {ULift.up x, ULift.up y, ULift.up z}
    have mkClique {t : Finset _} (hc : (H (C x y)).IsClique (t : Set _))
        (ht : t.card = 3) : (H (C x y)).IsNClique 3 t :=
      ⟨by assumption, by assumption⟩
    refine mkClique ?_ ?_
    · intro u hu v hv huv
      simp only [Finset.mem_coe, Finset.mem_insert, Finset.mem_singleton] at hu hv
      have hba := hab.symm
      have hca := hac.symm
      have hcb := hbc.symm
      grind only
    · refine Finset.card_eq_three.mpr ⟨.up x, .up y, .up z, ?_⟩
      have hxy := hab.ne
      have hxz := hac.ne
      have hyz := hbc.ne
      grind only

/--
**Monotonicity**: If `G` is a countable union of triangle-free graphs and `H ≤ G` (i.e., `H` is
a subgraph of `G`), then `H` is also a countable union of triangle-free graphs.

**Proof**: If `G = ⨆ i, G_i` with each `G_i` triangle-free, then `H = ⨆ i, H ⊓ G_i`.
Each `H ⊓ G_i` is triangle-free because it is a subgraph of `G_i`.
-/
theorem erdos_595.variants.subgraph_of_countable_union
    {V : Type*} {G H : SimpleGraph V}
    (hH : H ≤ G) (hG : IsCountableUnionOfTriangleFree G) :
    IsCountableUnionOfTriangleFree H := by
  obtain ⟨f, hf_free, hf_eq⟩ := hG
  refine ⟨fun i => H ⊓ f i, fun i => (hf_free i).anti inf_le_right, ?_⟩
  ext a b
  simp only [iSup_adj, inf_adj]
  constructor
  · intro hab
    have habG : G.Adj a b := hH hab
    rw [hf_eq, iSup_adj] at habG
    obtain ⟨i, hi⟩ := habG
    exact ⟨i, hab, hi⟩
  · rintro ⟨i, hHab, _⟩
    exact hHab

/--
**Triangle-free graphs are trivially countable unions of triangle-free graphs**: if `G` is
already triangle-free, then `G = ⨆ i : ℕ, G_i` where `G_0 = G` and `G_i = ⊥` for `i ≥ 1`.
-/
theorem erdos_595.variants.triangle_free_is_union
    {V : Type*} (G : SimpleGraph V) (hG : G.CliqueFree 3) :
    IsCountableUnionOfTriangleFree G := by
  refine ⟨fun i => if i = 0 then G else ⊥, fun i => ?_, ?_⟩
  · by_cases h : i = 0
    · simp [h, hG]
    · simp [h, cliqueFree_bot (by norm_num : 2 ≤ 3)]
  · ext a b
    simp only [iSup_adj]
    constructor
    · intro hab
      exact ⟨0, by simp [hab]⟩
    · rintro ⟨i, hi⟩
      by_cases h : i = 0
      · simp [h] at hi; exact hi
      · simp [h] at hi

/--
**The complete graph `⊤` on `ℕ` is a countable union of triangle-free graphs**: we decompose
it into the family of star graphs `{H_m}_{m : ℕ}`, where `H_m` is the graph with edges `{m, n}`
for all `n ≠ m`. Each star is triangle-free (any two non-center vertices share no edge within
the star), and their union covers all edges of `⊤`.

**Proof sketch (star triangle-free):** If `{a, b, c}` were a triangle in `H_m`, then each of
the three edges `{a, b}`, `{a, c}`, `{b, c}` would pass through `m`. In particular, from
`{a, b}` we get `a = m` or `b = m`; from `{b, c}` we get `b = m` or `c = m`. Case analysis
shows that two vertices must equal `m`, contradicting the triangle having three distinct vertices.
-/
theorem erdos_595.variants.complete_nat_is_union :
    IsCountableUnionOfTriangleFree (⊤ : SimpleGraph ℕ) := by
  -- Star at m: edges are all {a, b} where a = m or b = m (and a ≠ b, by SimpleGraph.fromRel).
  refine ⟨fun m => SimpleGraph.fromRel (fun (a b : ℕ) => a = m ∨ b = m),
          fun m => ?_, ?_⟩
  · -- Each star H_m is triangle-free.
    rw [CliqueFree]
    intro s hs
    simp only [isNClique_iff] at hs
    obtain ⟨hs_clique, hs_card⟩ := hs
    rw [isClique_iff] at hs_clique
    obtain ⟨a, b, c, hab, hac, hbc, hs_eq⟩ := Finset.card_eq_three.mp hs_card
    -- Extract membership in s.
    have ha : a ∈ s := hs_eq ▸ Finset.mem_insert_self a _
    have hb : b ∈ s := hs_eq ▸ Finset.mem_insert.mpr
                        (Or.inr (Finset.mem_insert_self b _))
    have hc : c ∈ s := hs_eq ▸ Finset.mem_insert.mpr
                        (Or.inr (Finset.mem_insert.mpr (Or.inr (Finset.mem_singleton_self c))))
    -- Each pair is adjacent in H_m.
    have hab_adj := hs_clique ha hb hab
    have hac_adj := hs_clique ha hc hac
    have hbc_adj := hs_clique hb hc hbc
    -- fromRel_adj: (fromRel r).Adj x y ↔ x ≠ y ∧ (r x y ∨ r y x)
    -- For r x y = (x = m ∨ y = m): r x y ∨ r y x simplifies to x = m ∨ y = m.
    simp only [fromRel_adj] at hab_adj hac_adj hbc_adj
    -- Extract "a = m or b = m", "a = m or c = m", "b = m or c = m".
    have ham_or_bm : a = m ∨ b = m := hab_adj.2.elim id Or.symm
    have ham_or_cm : a = m ∨ c = m := hac_adj.2.elim id Or.symm
    have hbm_or_cm : b = m ∨ c = m := hbc_adj.2.elim id Or.symm
    -- Case analysis: whichever vertex equals m forces another to equal m as well,
    -- contradicting distinctness.
    rcases ham_or_bm with rfl | rfl
    · -- a = m
      rcases hbm_or_cm with rfl | rfl
      · exact absurd rfl hab   -- b = a = m
      · exact absurd rfl hac   -- c = a = m
    · -- b = m
      rcases ham_or_cm with rfl | rfl
      · exact hab.symm rfl  -- a = b = m, so a = m and b = m, contradiction
      · exact hbc rfl       -- c = b = m, so b = c, contradiction
  · -- The union ⨆ m, H_m equals ⊤.
    ext a b
    simp only [iSup_adj, fromRel_adj, top_adj]
    -- Goal: a ≠ b ↔ ∃ m, a ≠ b ∧ ((a = m ∨ b = m) ∨ (b = m ∨ a = m))
    exact ⟨fun hab => ⟨a, hab, Or.inl (Or.inl rfl)⟩,
           fun ⟨_, hne, _⟩ => hne⟩

/--
**The complete graph `⊤` on `Fin 4` is not $K_4$-free**: `⊤` on `Fin 4` equals the complete
graph $K_4$, so it contains $K_4$ as a subgraph and is not $K_4$-free.

This sanity check confirms the $K_4$-free hypothesis of Problem 595 is non-trivial.
-/
theorem erdos_595.variants.K4_not_cliqueFree :
    ¬ (⊤ : SimpleGraph (Fin 4)).CliqueFree 4 := by
  rw [SimpleGraph.not_cliqueFree_iff_top_isContained]
  exact IsContained.of_le fun ⦃v w⦄ a ↦ a

/--
**Reformulation via edge colourings**: A graph `G` is a countable union of triangle-free graphs
if and only if there is a colouring of the edges of `G` by `ℕ` such that no monochromatic
triangle exists.

More precisely: `IsCountableUnionOfTriangleFree G` is equivalent to the existence of a map
`c : G.edgeSet → ℕ` such that for each `n : ℕ`, the subgraph of edges coloured `n` is triangle-free.
-/
theorem erdos_595.variants.reformulation_edge_colouring {V : Type*} (G : SimpleGraph V) :
    IsCountableUnionOfTriangleFree G ↔
    ∃ c : G.edgeSet → ℕ,
      ∀ n : ℕ,
        (SimpleGraph.fromEdgeSet {e | ∃ h : e ∈ G.edgeSet, c ⟨e, h⟩ = n}).CliqueFree 3 := by
  -- Note: `c : G.edgeSet → ℕ` is exactly `EdgeLabeling G ℕ`, and the `fromEdgeSet` expression
  -- is exactly `EdgeLabeling.labelGraph c n`. We use `EdgeLabeling.iSup_labelGraph` for (←).
  constructor
  · -- (→): Given H : ℕ → SimpleGraph V with G = ⨆ H i and each H i triangle-free,
    -- construct c : G.edgeSet → ℕ by choosing some i containing each edge classically.
    rintro ⟨H, hH_free, hH_eq⟩
    -- For each edge e = s(a,b) of G, use iSup_adj to find some H i containing it.
    -- We use Sym2.ind to destructure e into s(a,b) form and then apply mem_edgeSet + iSup_adj.
    have hcov : ∀ e : G.edgeSet, ∃ i, (e : Sym2 V) ∈ (H i).edgeSet :=
      fun ⟨e, he⟩ => Sym2.ind (fun a b he => by
        rw [hH_eq, mem_edgeSet, iSup_adj] at he
        exact he.imp fun i hi => hi) e he
    -- Define c by classical choice of the covering index.
    refine ⟨fun e => (hcov e).choose, fun n => ?_⟩
    -- Show the subgraph of edges coloured n is a subgraph of H n, hence triangle-free.
    apply (hH_free n).anti
    intro x y hxy
    rw [fromEdgeSet_adj] at hxy
    obtain ⟨⟨h_mem, h_eq⟩, _⟩ := hxy
    -- h_eq : (hcov ⟨s(x,y), h_mem⟩).choose = n
    -- choose_spec gives s(x,y) ∈ (H (choose)).edgeSet; after rewriting with h_eq, in H n.
    have hspec := (hcov ⟨s(x, y), h_mem⟩).choose_spec
    simp only [h_eq] at hspec
    exact hspec
  · -- (←): Given c : G.edgeSet → ℕ, define H n = fromEdgeSet {e | ∃ h, c ⟨e,h⟩ = n}.
    -- This is EdgeLabeling.labelGraph c n, so ⨆ n, H n = G by iSup_labelGraph.
    rintro ⟨c, hc⟩
    refine ⟨fun n => SimpleGraph.fromEdgeSet {e | ∃ h : e ∈ G.edgeSet, c ⟨e, h⟩ = n},
            hc, ?_⟩
    -- G = ⨆ n, (labelGraph c n) follows from EdgeLabeling.iSup_labelGraph.
    exact (EdgeLabeling.iSup_labelGraph (G := G) c).symm

end Erdos595
