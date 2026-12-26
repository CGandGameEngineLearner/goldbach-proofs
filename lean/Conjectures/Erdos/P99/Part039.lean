import Mathlib
import Conjectures.Erdos.P99.Part037

/-!
Port of HAClinton/erdos99-lean (v1.2.0, commit 9b6fb00edb36e2997ea757fab97ef02ad00e53ec)
Copyright 2026 Hunter Clinton. Licensed under the Apache License, Version 2.0.
Includes files from factory-ahmet-demirbas/erdos99-reduction (commit 6ac62e9, Apache-2.0),
which adapts Naveen18888/Erdos-99-Partial (commit d2bab08, Apache-2.0) and a lemma by
sanchan in lefttosolve2/open-math-agents (Apache-2.0).
Statement matches google-deepmind/formal-conjectures ErdosProblems/99 (commit 9097e2f,
Apache-2.0) and the frozen Goldbach task L-erdos-p99.
Adaptations: bundled and split for file-size and file-count limits, comments stripped,
inline FC99 defs, scoped limit options, instance fields exposed directly, root-prefixed
declarations placed at root scope, add-prefixed continuation lines joined, module-local
helper names disambiguated. Mathematical content unchanged.
-/

section -- Erdos99Lean.Walk
open scoped Classical
namespace Erdos99Lean
section Orbits
variable {α : Type*}
def Reach (σ : α → α) (d e : α) : Prop := ∃ n : ℕ, σ^[n] d = e
theorem reach_refl (σ : α → α) (d : α) : Reach σ d d := ⟨0, rfl⟩
theorem reach_trans {σ : α → α} {a b c : α} (h1 : Reach σ a b) (h2 : Reach σ b c) : Reach σ a c := by
  obtain ⟨m, rfl⟩ := h1
  obtain ⟨n, rfl⟩ := h2
  exact ⟨n + m, by rw [Function.iterate_add_apply]⟩
theorem reach_apply (σ : α → α) (d : α) : Reach σ d (σ d) := ⟨1, rfl⟩
theorem reach_iterate (σ : α → α) (d : α) (n : ℕ) : Reach σ d (σ^[n] d) := ⟨n, rfl⟩
theorem exists_period {σ : α → α} {D : Finset α} (hmaps : Set.MapsTo σ D D) (hinj : Set.InjOn σ D)
    {d : α} (hd : d ∈ D) : ∃ m, 0 < m ∧ σ^[m] d = d := by
  obtain ⟨i, -, j, -, hij, heq⟩ := Finset.exists_ne_map_eq_of_card_lt_of_maps_to
    (s := Finset.range (D.card + 1)) (t := D) (by simp) (f := fun k => σ^[k] d)
    (fun k _ => (hmaps.iterate k) hd)
  rcases lt_or_gt_of_ne hij with h | h
  · refine ⟨j - i, by omega, ?_⟩
    have h2 : σ^[i] (σ^[j - i] d) = σ^[i] d := by
      rw [← Function.iterate_add_apply, Nat.add_sub_cancel' h.le]
      exact heq.symm
    exact (hinj.iterate hmaps i) ((hmaps.iterate _) hd) hd h2
  · refine ⟨i - j, by omega, ?_⟩
    have h2 : σ^[j] (σ^[i - j] d) = σ^[j] d := by
      rw [← Function.iterate_add_apply, Nat.add_sub_cancel' h.le]
      exact heq
    exact (hinj.iterate hmaps j) ((hmaps.iterate _) hd) hd h2
theorem reach_symm' {σ : α → α} {D : Finset α} (hmaps : Set.MapsTo σ D D) (hinj : Set.InjOn σ D)
    {d e : α} (hd : d ∈ D) (h : Reach σ d e) : Reach σ e d := by
  obtain ⟨n, rfl⟩ := h
  obtain ⟨m, hm, hmd⟩ := exists_period hmaps hinj hd
  have hk : ∀ k, σ^[m * k] d = d := by
    intro k
    induction k with
    | zero => rfl
    | succ k ih => rw [Nat.mul_succ, Function.iterate_add_apply, hmd, ih]
  refine ⟨m * n - n, ?_⟩
  rw [← Function.iterate_add_apply, Nat.sub_add_cancel (Nat.le_mul_of_pos_left n hm), hk]
noncomputable def orbitIn (σ : α → α) (D : Finset α) (d : α) : Finset α :=
  D.filter (fun e => Reach σ d e)
noncomputable def numOrbits (σ : α → α) (D : Finset α) : ℕ := (D.image (orbitIn σ D)).card
theorem mem_orbitIn {σ : α → α} {D : Finset α} {d e : α} :
    e ∈ orbitIn σ D d ↔ e ∈ D ∧ Reach σ d e := Finset.mem_filter
theorem self_mem_orbitIn {σ : α → α} {D : Finset α} {d : α} (hd : d ∈ D) : d ∈ orbitIn σ D d :=
  mem_orbitIn.2 ⟨hd, reach_refl σ d⟩
theorem orbitIn_eq_of_reach {σ : α → α} {D : Finset α} (hmaps : Set.MapsTo σ D D)
    (hinj : Set.InjOn σ D) {d e : α} (hd : d ∈ D) (h : Reach σ d e) :
    orbitIn σ D e = orbitIn σ D d := by
  ext x
  rw [mem_orbitIn, mem_orbitIn]
  constructor
  · rintro ⟨hx, hex⟩
    exact ⟨hx, reach_trans h hex⟩
  · rintro ⟨hx, hdx⟩
    exact ⟨hx, reach_trans (reach_symm' hmaps hinj hd h) hdx⟩
theorem reach_of_orbitIn_eq {σ : α → α} {D : Finset α} {d e : α} (he : e ∈ D)
    (h : orbitIn σ D d = orbitIn σ D e) : Reach σ d e := by
  have h1 : e ∈ orbitIn σ D e := self_mem_orbitIn he
  rw [← h] at h1
  exact (mem_orbitIn.1 h1).2
theorem card_le_numOrbits {β : Type*} {σ : α → α} {D : Finset α} {F : Finset β}
    {φ : β → Finset α} (hinj : Set.InjOn φ F) (hφ : ∀ f ∈ F, ∃ d ∈ D, orbitIn σ D d = φ f) :
    F.card ≤ numOrbits σ D := by
  unfold numOrbits
  rw [← Finset.card_image_of_injOn hinj]
  apply Finset.card_le_card
  intro O hO
  obtain ⟨f, hf, rfl⟩ := Finset.mem_image.1 hO
  obtain ⟨d, hd, hdf⟩ := hφ f hf
  exact Finset.mem_image.2 ⟨d, hd, hdf⟩
theorem exists_label_of_numOrbits_le {β : Type*} {σ : α → α} {D : Finset α} {F : Finset β}
    {φ : β → Finset α} (hinj : Set.InjOn φ F) (hφ : ∀ f ∈ F, ∃ d ∈ D, orbitIn σ D d = φ f)
    (hle : numOrbits σ D ≤ F.card) {d : α} (hd : d ∈ D) : ∃ f ∈ F, φ f = orbitIn σ D d := by
  have hsub : F.image φ ⊆ D.image (orbitIn σ D) := by
    intro O hO
    obtain ⟨f, hf, rfl⟩ := Finset.mem_image.1 hO
    obtain ⟨d, hd, hdf⟩ := hφ f hf
    exact Finset.mem_image.2 ⟨d, hd, hdf⟩
  have heq : F.image φ = D.image (orbitIn σ D) := by
    apply Finset.eq_of_subset_of_card_le hsub
    rw [Finset.card_image_of_injOn hinj]
    exact hle
  have hmem : orbitIn σ D d ∈ F.image φ := by
    rw [heq]
    exact Finset.mem_image_of_mem _ hd
  exact Finset.mem_image.1 hmem
theorem numOrbits_le_one {σ : α → α} {D : Finset α} (hmaps : Set.MapsTo σ D D)
    (hinj : Set.InjOn σ D) {d0 : α} (hd0 : d0 ∈ D) (h : ∀ e ∈ D, Reach σ d0 e) :
    numOrbits σ D ≤ 1 := by
  unfold numOrbits
  rw [Finset.card_le_one]
  intro O1 h1 O2 h2
  obtain ⟨e1, he1, rfl⟩ := Finset.mem_image.1 h1
  obtain ⟨e2, he2, rfl⟩ := Finset.mem_image.1 h2
  rw [orbitIn_eq_of_reach hmaps hinj hd0 (h e1 he1), orbitIn_eq_of_reach hmaps hinj hd0 (h e2 he2)]
theorem iterate_eq_of_avoid {σ σ' : α → α} {D' P : Finset α} (hmaps' : Set.MapsTo σ' D' D')
    (hagree : ∀ x ∈ D', x ∉ P → σ x = σ' x) {d : α} (hd : d ∈ D') :
    ∀ n, (∀ k < n, σ'^[k] d ∉ P) → σ^[n] d = σ'^[n] d := by
  intro n
  induction n with
  | zero => intro _; rfl
  | succ n ih =>
    intro h
    rw [Function.iterate_succ_apply', Function.iterate_succ_apply',
      ih (fun k hk => h k (by omega))]
    exact hagree _ ((hmaps'.iterate n) hd) (h n (by omega))
theorem numOrbits_splice {σ σ' : α → α} {D D' P : Finset α}
    (hDD : D' ⊆ D) (hmaps : Set.MapsTo σ D D) (hinj : Set.InjOn σ D)
    (hmaps' : Set.MapsTo σ' D' D') (hP : P ⊆ D') (hPne : P.Nonempty)
    (hagree : ∀ x ∈ D', x ∉ P → σ x = σ' x)
    (hnew : ∀ x ∈ D, x ∉ D' → ∃ p ∈ P, Reach σ p x) :
    numOrbits σ D + 1 ≤ numOrbits σ' D' + P.card := by
  obtain ⟨p0, hp0⟩ := hPne
  set Q := D'.filter (fun d => ∀ p ∈ P, ¬ Reach σ' d p) with hQ
  have hQeq : ∀ d ∈ Q, orbitIn σ D d = orbitIn σ' D' d := by
    intro d hdQ
    obtain ⟨hd, hav⟩ := Finset.mem_filter.1 hdQ
    have hit : ∀ n, σ^[n] d = σ'^[n] d := fun n => iterate_eq_of_avoid hmaps' hagree hd n
      (fun k _ hk => hav _ hk ⟨k, rfl⟩)
    ext e
    rw [mem_orbitIn, mem_orbitIn]
    constructor
    · rintro ⟨-, n, rfl⟩
      exact ⟨by rw [hit n]; exact (hmaps'.iterate n) hd, n, (hit n).symm⟩
    · rintro ⟨he, n, rfl⟩
      exact ⟨hDD he, n, hit n⟩
  have hsub : D.image (orbitIn σ D) ⊆ P.image (orbitIn σ D) ∪ Q.image (orbitIn σ' D') := by
    intro O hO
    obtain ⟨d, hd, rfl⟩ := Finset.mem_image.1 hO
    by_cases h : ∃ p ∈ P, Reach σ d p
    · obtain ⟨p, hp, hdp⟩ := h
      exact Finset.mem_union_left _ (Finset.mem_image.2 ⟨p, hp, orbitIn_eq_of_reach hmaps hinj hd hdp⟩)
    · push Not at h
      have hdD' : d ∈ D' := by
        by_contra hn
        obtain ⟨p, hp, hpd⟩ := hnew d hd hn
        exact h p hp (reach_symm' hmaps hinj (hDD (hP hp)) hpd)
      have hdQ : d ∈ Q := by
        refine Finset.mem_filter.2 ⟨hdD', fun p hp hdp => ?_⟩
        obtain ⟨n0, hn0⟩ := hdp
        have hex : ∃ n, σ'^[n] d ∈ P := ⟨n0, hn0 ▸ hp⟩
        have hspec := Nat.find_spec hex
        have hmin : ∀ k < Nat.find hex, σ'^[k] d ∉ P := fun k hk => Nat.find_min hex hk
        have heq := iterate_eq_of_avoid hmaps' hagree hdD' _ hmin
        exact h _ hspec ⟨_, heq⟩
      exact Finset.mem_union_right _ (Finset.mem_image.2 ⟨d, hdQ, (hQeq d hdQ).symm⟩)
  have hQsub : Q.image (orbitIn σ' D') ⊆ (D'.image (orbitIn σ' D')).erase (orbitIn σ' D' p0) := by
    intro O hO
    obtain ⟨d, hdQ, rfl⟩ := Finset.mem_image.1 hO
    obtain ⟨hd, hav⟩ := Finset.mem_filter.1 hdQ
    refine Finset.mem_erase.2 ⟨fun heq => ?_, Finset.mem_image_of_mem _ hd⟩
    exact hav p0 hp0 (reach_of_orbitIn_eq (hP hp0) heq)
  have hmem : orbitIn σ' D' p0 ∈ D'.image (orbitIn σ' D') := Finset.mem_image_of_mem _ (hP hp0)
  have h1 := Finset.card_le_card hsub
  have h2 := Finset.card_union_le (P.image (orbitIn σ D)) (Q.image (orbitIn σ' D'))
  have h3 := Finset.card_image_le (s := P) (f := orbitIn σ D)
  have h4 := Finset.card_le_card hQsub
  rw [Finset.card_erase_of_mem hmem] at h4
  have h5 := Finset.card_pos.2 ⟨_, hmem⟩
  unfold numOrbits
  omega
end Orbits
noncomputable def ang (v x : ℂ) : ℝ := Complex.arg (x - v)
noncomputable def nbrs (V : Finset ℂ) (E : Finset (Sym2 ℂ)) (v : ℂ) : Finset ℂ :=
  V.filter (fun x => s(v, x) ∈ E)
theorem mem_nbrs {V : Finset ℂ} {E : Finset (Sym2 ℂ)} {v x : ℂ} :
    x ∈ nbrs V E v ↔ x ∈ V ∧ s(v, x) ∈ E := Finset.mem_filter
theorem mem_nbrs_of_mem {V : Finset ℂ} {E : Finset (Sym2 ℂ)} (hP : EstablishedExternalResults.IsPlaneGraph V E) {v x : ℂ}
    (he : s(v, x) ∈ E) : x ∈ nbrs V E v :=
  mem_nbrs.2 ⟨hP.mem_V _ he x (Sym2.mem_mk_right _ _), he⟩
theorem polar_ang (v x : ℂ) : (‖x - v‖ : ℂ) * Complex.exp (ang v x * Complex.I) = x - v :=
  Complex.norm_mul_exp_arg_mul_I (x - v)
theorem mem_segment_of_ang_eq {v a b : ℂ} (hab : ‖a - v‖ ≤ ‖b - v‖) (hb : b ≠ v)
    (h : ang v a = ang v b) : a ∈ segment ℝ v b := by
  have hbpos : 0 < ‖b - v‖ := norm_pos_iff.2 (sub_ne_zero.2 hb)
  set t := ‖a - v‖ / ‖b - v‖ with ht
  have ht1 : t ≤ 1 := by rw [ht, div_le_one hbpos]; exact hab
  have ht0 : 0 ≤ t := by positivity
  refine ⟨1 - t, t, by linarith, ht0, by ring, ?_⟩
  have ha := polar_ang v a
  have hb' := polar_ang v b
  rw [h] at ha
  set e := Complex.exp (ang v b * Complex.I)
  have htn : (t : ℂ) * ‖b - v‖ = ‖a - v‖ := by
    have : (‖b - v‖ : ℂ) ≠ 0 := by exact_mod_cast hbpos.ne'
    rw [ht]
    push_cast
    field_simp
  simp only [Complex.real_smul]
  push_cast
  linear_combination (-(t : ℂ)) * hb' + ha + e * htn
theorem ang_injOn {V : Finset ℂ} {E : Finset (Sym2 ℂ)} (hP : EstablishedExternalResults.IsPlaneGraph V E) (v : ℂ) :
    Set.InjOn (ang v) (nbrs V E v) := by
  intro a ha b hb h
  have ha' := mem_nbrs.1 ha
  have hb' := mem_nbrs.1 hb
  have hav : a ≠ v := (ne_of_mem_edges hP ha'.2).symm
  have hbv : b ≠ v := (ne_of_mem_edges hP hb'.2).symm
  rcases le_total ‖a - v‖ ‖b - v‖ with hle | hle
  · have hseg := mem_segment_of_ang_eq hle hbv h
    have hm := hP.vertex_mem _ hb'.2 a ha'.1 (by rw [EstablishedExternalResults.edgeSeg_mk]; exact hseg)
    rcases Sym2.mem_iff.1 hm with h1 | h1
    · exact absurd h1 hav
    · exact h1
  · have hseg := mem_segment_of_ang_eq hle hav h.symm
    have hm := hP.vertex_mem _ ha'.2 b hb'.1 (by rw [EstablishedExternalResults.edgeSeg_mk]; exact hseg)
    rcases Sym2.mem_iff.1 hm with h1 | h1
    · exact absurd h1 hbv
    · exact h1.symm
def IsCwSucc (N : Finset ℂ) (v u w : ℂ) : Prop :=
  w ∈ N ∧ ((ang v w < ang v u ∧ ∀ x ∈ N, ang v x < ang v u → ang v x ≤ ang v w) ∨
    ((∀ x ∈ N, ang v u ≤ ang v x) ∧ ∀ x ∈ N, ang v x ≤ ang v w))
theorem exists_isCwSucc {N : Finset ℂ} {v u : ℂ} (hu : u ∈ N) : ∃ w, IsCwSucc N v u w := by
  by_cases h : ∃ x ∈ N, ang v x < ang v u
  · obtain ⟨x0, hx0, hlt0⟩ := h
    obtain ⟨w, hw, hmax⟩ := (N.filter (fun x => ang v x < ang v u)).exists_max_image (ang v)
      ⟨x0, Finset.mem_filter.2 ⟨hx0, hlt0⟩⟩
    obtain ⟨hwN, hwlt⟩ := Finset.mem_filter.1 hw
    exact ⟨w, hwN, Or.inl ⟨hwlt, fun x hx hxlt => hmax x (Finset.mem_filter.2 ⟨hx, hxlt⟩)⟩⟩
  · push Not at h
    obtain ⟨w, hw, hmax⟩ := N.exists_max_image (ang v) ⟨u, hu⟩
    exact ⟨w, hw, Or.inr ⟨h, hmax⟩⟩
theorem IsCwSucc.unique {N : Finset ℂ} {v u w w' : ℂ} (hinj : Set.InjOn (ang v) N)
    (h : IsCwSucc N v u w) (h' : IsCwSucc N v u w') : w = w' := by
  obtain ⟨hw, h1 | h1⟩ := h <;> obtain ⟨hw', h2 | h2⟩ := h'
  · exact hinj hw hw' (le_antisymm (h2.2 w hw h1.1) (h1.2 w' hw' h2.1))
  · exact absurd (h2.1 w hw) (not_le.2 h1.1)
  · exact absurd (h1.1 w' hw') (not_le.2 h2.1)
  · exact hinj hw hw' (le_antisymm (h2.2 w hw) (h1.2 w' hw'))
theorem IsCwSucc.inj {N : Finset ℂ} {v u u' w : ℂ} (hinj : Set.InjOn (ang v) N) (hu : u ∈ N)
    (hu' : u' ∈ N) (h : IsCwSucc N v u w) (h' : IsCwSucc N v u' w) : u = u' := by
  obtain ⟨-, h1 | h1⟩ := h <;> obtain ⟨-, h2 | h2⟩ := h'
  · rcases lt_trichotomy (ang v u) (ang v u') with hlt | heq | hgt
    · have := h2.2 u hu hlt
      linarith [h1.1]
    · exact hinj hu hu' heq
    · have := h1.2 u' hu' hgt
      linarith [h2.1]
  · have := h2.2 u hu
    linarith [h1.1]
  · have := h1.2 u' hu'
    linarith [h2.1]
  · exact hinj hu hu' (le_antisymm (h1.1 u' hu') (h2.1 u hu))
theorem IsCwSucc.mono {N N' : Finset ℂ} {v u w : ℂ} (h : IsCwSucc N v u w) (hNN : N' ⊆ N)
    (hw : w ∈ N') : IsCwSucc N' v u w := by
  obtain ⟨-, h1 | h1⟩ := h
  · exact ⟨hw, Or.inl ⟨h1.1, fun x hx => h1.2 x (hNN hx)⟩⟩
  · exact ⟨hw, Or.inr ⟨fun x hx => h1.1 x (hNN hx), fun x hx => h1.2 x (hNN hx)⟩⟩
theorem IsCwSucc.eq_of_self {N : Finset ℂ} {v u : ℂ} (hinj : Set.InjOn (ang v) N)
    (h : IsCwSucc N v u u) : ∀ x ∈ N, x = u := by
  obtain ⟨hu, h1 | h1⟩ := h
  · exact absurd h1.1 (lt_irrefl _)
  · intro x hx
    exact hinj hx hu (le_antisymm (h1.2 x hx) (h1.1 x hx))
theorem isCwSucc_of_subsingleton {N : Finset ℂ} {v u : ℂ} (hu : u ∈ N) (h : ∀ x ∈ N, x = u) :
    IsCwSucc N v u u :=
  ⟨hu, Or.inr ⟨fun x hx => by rw [h x hx], fun x hx => by rw [h x hx]⟩⟩
noncomputable def rotCw (V : Finset ℂ) (E : Finset (Sym2 ℂ)) (v u : ℂ) : ℂ :=
  Classical.epsilon (IsCwSucc (nbrs V E v) v u)
theorem isCwSucc_rotCw {V : Finset ℂ} {E : Finset (Sym2 ℂ)} {v u : ℂ} (hu : u ∈ nbrs V E v) :
    IsCwSucc (nbrs V E v) v u (rotCw V E v u) :=
  Classical.epsilon_spec (exists_isCwSucc hu)
theorem rotCw_eq {V : Finset ℂ} {E : Finset (Sym2 ℂ)} (hP : EstablishedExternalResults.IsPlaneGraph V E) {v u w : ℂ}
    (hu : u ∈ nbrs V E v) (h : IsCwSucc (nbrs V E v) v u w) : rotCw V E v u = w :=
  (isCwSucc_rotCw hu).unique (ang_injOn hP v) h
theorem rotCw_mem {V : Finset ℂ} {E : Finset (Sym2 ℂ)} {v u : ℂ} (hu : u ∈ nbrs V E v) :
    rotCw V E v u ∈ nbrs V E v :=
  (isCwSucc_rotCw hu).1
theorem rotCw_of_subgraph {V V' : Finset ℂ} {E E' : Finset (Sym2 ℂ)} (hP' : EstablishedExternalResults.IsPlaneGraph V' E')
    (hV : V' ⊆ V) (hE : E' ⊆ E) {t u : ℂ} (hu : s(t, u) ∈ E') (hw : s(t, rotCw V E t u) ∈ E') :
    rotCw V' E' t u = rotCw V E t u := by
  have hsub : nbrs V' E' t ⊆ nbrs V E t := by
    intro x hx
    obtain ⟨hxV, hxE⟩ := mem_nbrs.1 hx
    exact mem_nbrs.2 ⟨hV hxV, hE hxE⟩
  have hu' := mem_nbrs_of_mem hP' hu
  exact rotCw_eq hP' hu' ((isCwSucc_rotCw (hsub hu')).mono hsub (mem_nbrs_of_mem hP' hw))
noncomputable def darts (V : Finset ℂ) (E : Finset (Sym2 ℂ)) : Finset (ℂ × ℂ) :=
  (V ×ˢ V).filter (fun d => s(d.1, d.2) ∈ E)
theorem mem_darts {V : Finset ℂ} {E : Finset (Sym2 ℂ)} (hP : EstablishedExternalResults.IsPlaneGraph V E) {d : ℂ × ℂ} :
    d ∈ darts V E ↔ s(d.1, d.2) ∈ E := by
  unfold darts
  rw [Finset.mem_filter, Finset.mem_product]
  exact ⟨fun h => h.2, fun h => ⟨⟨hP.mem_V _ h _ (Sym2.mem_mk_left _ _),
    hP.mem_V _ h _ (Sym2.mem_mk_right _ _)⟩, h⟩⟩
noncomputable def faceSucc (V : Finset ℂ) (E : Finset (Sym2 ℂ)) (d : ℂ × ℂ) : ℂ × ℂ :=
  (d.2, rotCw V E d.2 d.1)
theorem faceSucc_fst (V : Finset ℂ) (E : Finset (Sym2 ℂ)) (d : ℂ × ℂ) : (faceSucc V E d).1 = d.2 :=
  rfl
theorem faceSucc_mapsTo {V : Finset ℂ} {E : Finset (Sym2 ℂ)} (hP : EstablishedExternalResults.IsPlaneGraph V E) :
    Set.MapsTo (faceSucc V E) (darts V E) (darts V E) := by
  intro d hd
  have hd' : s(d.2, d.1) ∈ E := by
    rw [Sym2.eq_swap]
    exact (mem_darts hP).1 hd
  have hm := rotCw_mem (mem_nbrs_of_mem hP hd')
  exact (mem_darts hP).2 (mem_nbrs.1 hm).2
theorem faceSucc_injOn {V : Finset ℂ} {E : Finset (Sym2 ℂ)} (hP : EstablishedExternalResults.IsPlaneGraph V E) :
    Set.InjOn (faceSucc V E) (darts V E) := by
  intro d hd d' hd' h
  have h2 : d.2 = d'.2 := congrArg Prod.fst h
  have hr : rotCw V E d.2 d.1 = rotCw V E d'.2 d'.1 := congrArg Prod.snd h
  have hu : d.1 ∈ nbrs V E d.2 := by
    refine mem_nbrs_of_mem hP ?_
    rw [Sym2.eq_swap]
    exact (mem_darts hP).1 hd
  have hu' : d'.1 ∈ nbrs V E d.2 := by
    refine mem_nbrs_of_mem hP ?_
    rw [h2, Sym2.eq_swap]
    exact (mem_darts hP).1 hd'
  have hs' : IsCwSucc (nbrs V E d.2) d.2 d'.1 (rotCw V E d.2 d.1) := by
    rw [hr, h2]
    rw [h2] at hu'
    exact isCwSucc_rotCw hu'
  have h1 := (isCwSucc_rotCw hu).inj (ang_injOn hP d.2) hu hu' hs'
  exact Prod.ext h1 h2
theorem faceSucc_surj {V : Finset ℂ} {E : Finset (Sym2 ℂ)} (hP : EstablishedExternalResults.IsPlaneGraph V E) {x : ℂ × ℂ}
    (hx : x ∈ darts V E) : ∃ p ∈ darts V E, faceSucc V E p = x := by
  have himg : (darts V E).image (faceSucc V E) = darts V E :=
    Finset.eq_of_subset_of_card_le (fun y hy => by
      obtain ⟨p, hp, rfl⟩ := Finset.mem_image.1 hy
      exact faceSucc_mapsTo hP hp)
      (Finset.card_image_of_injOn (faceSucc_injOn hP)).ge
  rw [← himg] at hx
  exact Finset.mem_image.1 hx
theorem exists_local_radius {V : Finset ℂ} {E : Finset (Sym2 ℂ)} (hP : EstablishedExternalResults.IsPlaneGraph V E) {v : ℂ}
    (hv : v ∈ V) :
    ∃ r > 0, (∀ x ∈ V, x ≠ v → r ≤ dist v x) ∧
      ∀ y ∈ Metric.ball v r, y ∈ EstablishedExternalResults.drawing V E → y = v ∨ ∃ x ∈ nbrs V E v, y ∈ segment ℝ v x := by
  set H := EstablishedExternalResults.drawing (V.erase v) (E.filter (fun e => v ∉ e)) with hH
  have hvH : v ∉ H := by
    rintro (hv' | hv')
    · exact (Finset.notMem_erase v V) hv'
    · obtain ⟨e, he, hve⟩ := Set.mem_iUnion₂.1 hv'
      obtain ⟨heE, hnv⟩ := Finset.mem_filter.1 he
      exact hnv (hP.vertex_mem e heE v hv hve)
  obtain ⟨r, hr, hball⟩ := Metric.isOpen_iff.1
    (EstablishedExternalResults.isClosed_drawing _ _).isOpen_compl v hvH
  refine ⟨r, hr, fun x hx hxv => ?_, fun y hy hyd => ?_⟩
  · by_contra hlt
    push Not at hlt
    exact hball (Metric.mem_ball.2 (by rw [dist_comm]; exact hlt))
      (Or.inl (Finset.mem_erase.2 ⟨hxv, hx⟩))
  · by_cases hyv : y = v
    · exact Or.inl hyv
    · right
      rcases hyd with hyV | hyE
      · exact absurd (Or.inl (Finset.mem_erase.2 ⟨hyv, hyV⟩)) (hball hy)
      · obtain ⟨e, he, hye⟩ := Set.mem_iUnion₂.1 hyE
        by_cases hve : v ∈ e
        · obtain ⟨x, rfl⟩ : ∃ x, e = s(v, x) := ⟨Sym2.Mem.other hve, (Sym2.other_spec hve).symm⟩
          exact ⟨x, mem_nbrs_of_mem hP he, by rwa [EstablishedExternalResults.edgeSeg_mk] at hye⟩
        · exact absurd (Or.inr (Set.mem_iUnion₂.2 ⟨e, Finset.mem_filter.2 ⟨he, hve⟩, hye⟩))
            (hball hy)
noncomputable def sector (v : ℂ) (r lo hi : ℝ) : Set ℂ :=
  (fun p : ℝ × ℝ => v + (p.1 : ℂ) * Complex.exp (p.2 * Complex.I)) ''
    (Set.Ioo 0 r ×ˢ Set.Ioo lo hi)
theorem isPreconnected_sector (v : ℂ) (r lo hi : ℝ) : IsPreconnected (sector v r lo hi) :=
  (isPreconnected_Ioo.prod isPreconnected_Ioo).image _ (by fun_prop)
theorem mem_sector {v : ℂ} {r lo hi ρ θ : ℝ} (hρ : 0 < ρ) (hρr : ρ < r) (hθ : θ ∈ Set.Ioo lo hi) :
    v + (ρ : ℂ) * Complex.exp (θ * Complex.I) ∈ sector v r lo hi :=
  ⟨(ρ, θ), ⟨⟨hρ, hρr⟩, hθ⟩, rfl⟩
theorem sector_subset_compl {V : Finset ℂ} {E : Finset (Sym2 ℂ)} {v : ℂ} {r lo hi : ℝ}
    (hloc : ∀ y ∈ Metric.ball v r, y ∈ EstablishedExternalResults.drawing V E → y = v ∨ ∃ x ∈ nbrs V E v, y ∈ segment ℝ v x)
    (hgap : ∀ x ∈ nbrs V E v, ∀ θ ∈ Set.Ioo lo hi,
      Complex.exp (θ * Complex.I) ≠ Complex.exp (ang v x * Complex.I)) :
    sector v r lo hi ⊆ (EstablishedExternalResults.drawing V E)ᶜ := by
  intro y hy hyd
  obtain ⟨⟨ρ, θ⟩, ⟨⟨hρ0, hρr⟩, hθ⟩, rfl⟩ := hy
  change v + (ρ : ℂ) * Complex.exp (θ * Complex.I) ∈ EstablishedExternalResults.drawing V E at hyd
  have hnorm : ‖(ρ : ℂ) * Complex.exp (θ * Complex.I)‖ = ρ := by
    rw [norm_mul, Complex.norm_exp_ofReal_mul_I, mul_one, Complex.norm_real,
      Real.norm_of_nonneg hρ0.le]
  have hyb : v + (ρ : ℂ) * Complex.exp (θ * Complex.I) ∈ Metric.ball v r := by
    rw [Metric.mem_ball, dist_eq_norm, add_sub_cancel_left, hnorm]
    exact hρr
  rcases hloc _ hyb hyd with h | ⟨x, hx, hseg⟩
  · have h0 : (ρ : ℂ) * Complex.exp (θ * Complex.I) = 0 := by linear_combination h
    rw [h0, norm_zero] at hnorm
    exact lt_irrefl _ (hnorm ▸ hρ0)
  · rw [segment_eq_image'] at hseg
    obtain ⟨l, ⟨hl0, -⟩, hl⟩ := hseg
    simp only [Complex.real_smul] at hl
    have hpol := polar_ang v x
    have h2 : (ρ : ℂ) * Complex.exp (θ * Complex.I) =
        ((l * ‖x - v‖ : ℝ) : ℂ) * Complex.exp (ang v x * Complex.I) := by
      push_cast
      linear_combination -hl - (l : ℂ) * hpol
    have hn : ρ = l * ‖x - v‖ := by
      have h3 := congrArg norm h2
      rw [hnorm, norm_mul, Complex.norm_exp_ofReal_mul_I, mul_one, Complex.norm_real,
        Real.norm_of_nonneg (by positivity)] at h3
      exact h3
    have hρne : (ρ : ℂ) ≠ 0 := by exact_mod_cast hρ0.ne'
    rw [← hn] at h2
    exact hgap x hx θ hθ (mul_left_cancel₀ hρne h2)
theorem ang_gt (v x : ℂ) : -Real.pi < ang v x := Complex.neg_pi_lt_arg _
theorem ang_le (v x : ℂ) : ang v x ≤ Real.pi := Complex.arg_le_pi _
theorem exp_add_two_pi (θ : ℝ) :
    Complex.exp (((θ + 2 * Real.pi : ℝ) : ℂ) * Complex.I) = Complex.exp (θ * Complex.I) :=
  Complex.exp_eq_exp_iff_exists_int.2 ⟨1, by push_cast; ring⟩
theorem eq_add_int_of_exp_eq {θ φ : ℝ}
    (h : Complex.exp (θ * Complex.I) = Complex.exp (φ * Complex.I)) :
    ∃ n : ℤ, θ = φ + n * (2 * Real.pi) := by
  obtain ⟨n, hn⟩ := Complex.exp_eq_exp_iff_exists_int.1 h
  refine ⟨n, ?_⟩
  have h2 : ((θ : ℝ) : ℂ) * Complex.I = ((φ + n * (2 * Real.pi) : ℝ) : ℂ) * Complex.I := by
    rw [hn]
    push_cast
    ring
  exact_mod_cast mul_right_cancel₀ Complex.I_ne_zero h2
theorem gap_of_lt {N : Finset ℂ} {v u w : ℂ} (hmax : ∀ x ∈ N, ang v x < ang v u → ang v x ≤ ang v w) :
    ∀ x ∈ N, ∀ θ ∈ Set.Ioo (ang v w) (ang v u),
      Complex.exp (θ * Complex.I) ≠ Complex.exp (ang v x * Complex.I) := by
  intro x hx θ hθ h
  obtain ⟨n, hn⟩ := eq_add_int_of_exp_eq h
  obtain ⟨h1, h2⟩ := hθ
  have hxl := ang_gt v x
  have hxu := ang_le v x
  have hul := ang_le v u
  have hwl := ang_gt v w
  have hpi := Real.pi_pos
  rcases lt_trichotomy n 0 with hn0 | rfl | hn0
  · have h3 : (n : ℝ) ≤ -1 := by exact_mod_cast (show n ≤ -1 by omega)
    have h4 := mul_le_mul_of_nonneg_right h3 (by positivity : (0 : ℝ) ≤ 2 * Real.pi)
    linarith
  · have hn' : θ = ang v x := by simpa using hn
    have := hmax x hx (by rw [← hn']; exact h2)
    linarith
  · have h3 : (1 : ℝ) ≤ n := by exact_mod_cast (show 1 ≤ n by omega)
    have h4 := mul_le_mul_of_nonneg_right h3 (by positivity : (0 : ℝ) ≤ 2 * Real.pi)
    linarith
theorem gap_of_min {N : Finset ℂ} {v u w : ℂ} (hmin : ∀ x ∈ N, ang v u ≤ ang v x)
    (hmax : ∀ x ∈ N, ang v x ≤ ang v w) :
    ∀ x ∈ N, ∀ θ ∈ Set.Ioo (ang v w) (ang v u + 2 * Real.pi),
      Complex.exp (θ * Complex.I) ≠ Complex.exp (ang v x * Complex.I) := by
  intro x hx θ hθ h
  obtain ⟨n, hn⟩ := eq_add_int_of_exp_eq h
  obtain ⟨h1, h2⟩ := hθ
  have hxl := ang_gt v x
  have hxu := ang_le v x
  have hul := ang_le v u
  have hwl := ang_gt v w
  have hpi := Real.pi_pos
  have hux := hmin x hx
  have hxw := hmax x hx
  rcases lt_trichotomy n 0 with hn0 | rfl | hn0
  · have h3 : (n : ℝ) ≤ -1 := by exact_mod_cast (show n ≤ -1 by omega)
    have h4 := mul_le_mul_of_nonneg_right h3 (by positivity : (0 : ℝ) ≤ 2 * Real.pi)
    linarith
  · have hn' : θ = ang v x := by simpa using hn
    linarith
  · rcases (show n = 1 ∨ 2 ≤ n by omega) with rfl | hn2
    · have hn' : θ = ang v x + 2 * Real.pi := by simpa using hn
      linarith
    · have h3 : (2 : ℝ) ≤ n := by exact_mod_cast hn2
      have h4 := mul_le_mul_of_nonneg_right h3 (by positivity : (0 : ℝ) ≤ 2 * Real.pi)
      linarith
theorem exists_sector_left {V : Finset ℂ} {E : Finset (Sym2 ℂ)} (hP : EstablishedExternalResults.IsPlaneGraph V E) {u v : ℂ}
    (he : s(u, v) ∈ E) {r lo hi : ℝ} (hr : 0 < r) (hlohi : lo < hi)
    (hhi : Complex.exp (hi * Complex.I) = Complex.exp (ang v u * Complex.I)) :
    ∃ y ∈ sector v r lo hi, y ∈ leftFace V E u v := by
  have huv : u ≠ v := ne_of_mem_edges hP he
  have hn : 0 < ‖u - v‖ := norm_pos_iff.2 (sub_ne_zero.2 huv)
  set t := min (r / 2) (‖u - v‖ / 2) with ht
  have ht0 : 0 < t := lt_min (by linarith) (by linarith)
  have htr : t < r := lt_of_le_of_lt (min_le_left _ _) (by linarith)
  have htu : t < ‖u - v‖ := lt_of_le_of_lt (min_le_right _ _) (by linarith)
  have hpol := polar_ang v u
  have htn : ((t : ℂ) / (‖u - v‖ : ℂ)) * (‖u - v‖ : ℂ) = t := by
    have : (‖u - v‖ : ℂ) ≠ 0 := by exact_mod_cast hn.ne'
    field_simp
  have hzseg : v + (t : ℂ) * Complex.exp (hi * Complex.I) ∈ openSegment ℝ u v := by
    rw [openSegment_eq_image']
    refine ⟨1 - t / ‖u - v‖, ⟨?_, ?_⟩, ?_⟩
    · have : t / ‖u - v‖ < 1 := (div_lt_one hn).2 htu
      linarith
    · have : 0 < t / ‖u - v‖ := by positivity
      linarith
    · simp only [Complex.real_smul]
      push_cast
      rw [hhi]
      linear_combination (-(t : ℂ) / (‖u - v‖ : ℂ)) * hpol + Complex.exp (ang v u * Complex.I) * htn
  obtain ⟨ρ, hρ, hloc⟩ := leftFace_local hP he hzseg
  set g : ℝ → ℂ := fun δ => v + (t : ℂ) * Complex.exp (((hi - δ : ℝ) : ℂ) * Complex.I) with hg
  have hgc : Continuous g := by rw [hg]; fun_prop
  have hg0 : g 0 = v + (t : ℂ) * Complex.exp (hi * Complex.I) := by simp [hg]
  obtain ⟨ε, hε, hεg⟩ := Metric.continuous_iff.1 hgc 0 ρ hρ
  set δ := min (ε / 2) (min ((hi - lo) / 2) 1) with hδ
  have hδ0 : 0 < δ := lt_min (by linarith) (lt_min (by linarith) one_pos)
  have hδε : δ < ε := lt_of_le_of_lt (min_le_left _ _) (by linarith)
  have hδh : δ < hi - lo := lt_of_le_of_lt ((min_le_right _ _).trans (min_le_left _ _)) (by linarith)
  have hδ1 : δ ≤ 1 := (min_le_right _ _).trans (min_le_right _ _)
  refine ⟨g δ, mem_sector ht0 htr ⟨by linarith, by linarith⟩, hloc _ ?_ ?_⟩
  · rw [← hg0]
    exact hεg δ (by rw [Real.dist_eq, sub_zero, abs_of_pos hδ0]; exact hδε)
  · have hexp : Complex.exp (((hi - δ : ℝ) : ℂ) * Complex.I) =
        Complex.exp (ang v u * Complex.I) * Complex.exp (-(δ : ℂ) * Complex.I) := by
      rw [← hhi, ← Complex.exp_add]
      congr 1
      push_cast
      ring
    have hw : EstablishedExternalResults.wc u v (g δ) =
        1 - ((t / ‖u - v‖ : ℝ) : ℂ) * Complex.exp (-(δ : ℂ) * Complex.I) := by
      unfold EstablishedExternalResults.wc
      rw [div_eq_iff (sub_ne_zero.2 huv.symm), hg]
      simp only
      rw [hexp]
      push_cast
      linear_combination ((t : ℂ) / (‖u - v‖ : ℂ) * Complex.exp (-(δ : ℂ) * Complex.I)) * hpol -
        (Complex.exp (ang v u * Complex.I) * Complex.exp (-(δ : ℂ) * Complex.I)) * htn
    rw [hw, show (-(δ : ℂ)) = ((-δ : ℝ) : ℂ) by push_cast; ring, Complex.sub_im, Complex.one_im,
      Complex.im_ofReal_mul, Complex.exp_ofReal_mul_I_im, Real.sin_neg]
    have hs := Real.sin_pos_of_pos_of_lt_pi hδ0 (by linarith [Real.pi_gt_three])
    have hc : 0 < t / ‖u - v‖ := by positivity
    nlinarith
theorem exists_sector_right {V : Finset ℂ} {E : Finset (Sym2 ℂ)} (hP : EstablishedExternalResults.IsPlaneGraph V E) {v w : ℂ}
    (he : s(v, w) ∈ E) {r lo hi : ℝ} (hr : 0 < r) (hlohi : lo < hi)
    (hlo : Complex.exp (lo * Complex.I) = Complex.exp (ang v w * Complex.I)) :
    ∃ y ∈ sector v r lo hi, y ∈ leftFace V E v w := by
  have hwv : w ≠ v := (ne_of_mem_edges hP he).symm
  have hn : 0 < ‖w - v‖ := norm_pos_iff.2 (sub_ne_zero.2 hwv)
  set t := min (r / 2) (‖w - v‖ / 2) with ht
  have ht0 : 0 < t := lt_min (by linarith) (by linarith)
  have htr : t < r := lt_of_le_of_lt (min_le_left _ _) (by linarith)
  have htw : t < ‖w - v‖ := lt_of_le_of_lt (min_le_right _ _) (by linarith)
  have hpol := polar_ang v w
  have htn : ((t : ℂ) / (‖w - v‖ : ℂ)) * (‖w - v‖ : ℂ) = t := by
    have : (‖w - v‖ : ℂ) ≠ 0 := by exact_mod_cast hn.ne'
    field_simp
  have hzseg : v + (t : ℂ) * Complex.exp (lo * Complex.I) ∈ openSegment ℝ v w := by
    rw [openSegment_eq_image']
    refine ⟨t / ‖w - v‖, ⟨by positivity, (div_lt_one hn).2 htw⟩, ?_⟩
    simp only [Complex.real_smul]
    push_cast
    rw [hlo]
    linear_combination (-(t : ℂ) / (‖w - v‖ : ℂ)) * hpol + Complex.exp (ang v w * Complex.I) * htn
  obtain ⟨ρ, hρ, hloc⟩ := leftFace_local hP he hzseg
  set g : ℝ → ℂ := fun δ => v + (t : ℂ) * Complex.exp (((lo + δ : ℝ) : ℂ) * Complex.I) with hg
  have hgc : Continuous g := by rw [hg]; fun_prop
  have hg0 : g 0 = v + (t : ℂ) * Complex.exp (lo * Complex.I) := by simp [hg]
  obtain ⟨ε, hε, hεg⟩ := Metric.continuous_iff.1 hgc 0 ρ hρ
  set δ := min (ε / 2) (min ((hi - lo) / 2) 1) with hδ
  have hδ0 : 0 < δ := lt_min (by linarith) (lt_min (by linarith) one_pos)
  have hδε : δ < ε := lt_of_le_of_lt (min_le_left _ _) (by linarith)
  have hδh : δ < hi - lo := lt_of_le_of_lt ((min_le_right _ _).trans (min_le_left _ _)) (by linarith)
  have hδ1 : δ ≤ 1 := (min_le_right _ _).trans (min_le_right _ _)
  refine ⟨g δ, mem_sector ht0 htr ⟨by linarith, by linarith⟩, hloc _ ?_ ?_⟩
  · rw [← hg0]
    exact hεg δ (by rw [Real.dist_eq, sub_zero, abs_of_pos hδ0]; exact hδε)
  · have hexp : Complex.exp (((lo + δ : ℝ) : ℂ) * Complex.I) =
        Complex.exp (ang v w * Complex.I) * Complex.exp ((δ : ℂ) * Complex.I) := by
      rw [← hlo, ← Complex.exp_add]
      congr 1
      push_cast
      ring
    have hw : EstablishedExternalResults.wc v w (g δ) =
        ((t / ‖w - v‖ : ℝ) : ℂ) * Complex.exp ((δ : ℂ) * Complex.I) := by
      unfold EstablishedExternalResults.wc
      rw [div_eq_iff (sub_ne_zero.2 hwv), hg]
      simp only
      rw [hexp]
      push_cast
      linear_combination ((t : ℂ) / (‖w - v‖ : ℂ) * Complex.exp ((δ : ℂ) * Complex.I)) * hpol -
        (Complex.exp (ang v w * Complex.I) * Complex.exp ((δ : ℂ) * Complex.I)) * htn
    rw [hw, Complex.im_ofReal_mul, Complex.exp_ofReal_mul_I_im]
    have hs := Real.sin_pos_of_pos_of_lt_pi hδ0 (by linarith [Real.pi_gt_three])
    have hc : 0 < t / ‖w - v‖ := by positivity
    positivity
theorem sector_subset_leftFace {V : Finset ℂ} {E : Finset (Sym2 ℂ)} (hP : EstablishedExternalResults.IsPlaneGraph V E)
    {u v : ℂ} (he : s(u, v) ∈ E) {r lo hi : ℝ} (hr : 0 < r)
    (hloc : ∀ y ∈ Metric.ball v r, y ∈ EstablishedExternalResults.drawing V E → y = v ∨ ∃ x ∈ nbrs V E v, y ∈ segment ℝ v x)
    (hlohi : lo < hi) (hhi : Complex.exp (hi * Complex.I) = Complex.exp (ang v u * Complex.I))
    (hgap : ∀ x ∈ nbrs V E v, ∀ θ ∈ Set.Ioo lo hi,
      Complex.exp (θ * Complex.I) ≠ Complex.exp (ang v x * Complex.I)) :
    sector v r lo hi ⊆ leftFace V E u v := by
  have hsub := sector_subset_compl hloc hgap
  obtain ⟨y1, hy1S, hy1⟩ := exists_sector_left hP he hr hlohi hhi
  have hS := (isPreconnected_sector v r lo hi).subset_connectedComponentIn hy1S hsub
  have hF : connectedComponentIn (EstablishedExternalResults.drawing V E)ᶜ y1 = leftFace V E u v :=
    face_eq_of_mem (EstablishedExternalResults.mem_faces_iff.2 ⟨y1, hsub hy1S, rfl⟩) (leftFace_mem_faces hP he)
      (mem_connectedComponentIn (hsub hy1S)) hy1
  rw [← hF]
  exact hS
theorem leftFace_rotCw {V : Finset ℂ} {E : Finset (Sym2 ℂ)} (hP : EstablishedExternalResults.IsPlaneGraph V E) {u v : ℂ}
    (he : s(u, v) ∈ E) : leftFace V E v (rotCw V E v u) = leftFace V E u v := by
  have hv : v ∈ V := hP.mem_V _ he v (Sym2.mem_mk_right _ _)
  have hu : u ∈ nbrs V E v := mem_nbrs_of_mem hP (by rw [Sym2.eq_swap]; exact he)
  obtain ⟨r, hr, -, hloc⟩ := exists_local_radius hP hv
  have hw := isCwSucc_rotCw hu
  have hwE : s(v, rotCw V E v u) ∈ E := (mem_nbrs.1 hw.1).2
  obtain ⟨lo, hi, hlohi, hlo, hhi, hgap⟩ : ∃ lo hi : ℝ, lo < hi ∧
      Complex.exp (lo * Complex.I) = Complex.exp (ang v (rotCw V E v u) * Complex.I) ∧
      Complex.exp (hi * Complex.I) = Complex.exp (ang v u * Complex.I) ∧
      ∀ x ∈ nbrs V E v, ∀ θ ∈ Set.Ioo lo hi,
        Complex.exp (θ * Complex.I) ≠ Complex.exp (ang v x * Complex.I) := by
    rcases hw.2 with h | h
    · exact ⟨_, _, h.1, rfl, rfl, gap_of_lt h.2⟩
    · refine ⟨ang v (rotCw V E v u), ang v u + 2 * Real.pi, ?_, rfl, exp_add_two_pi _,
        gap_of_min h.1 h.2⟩
      linarith [ang_le v (rotCw V E v u), ang_gt v u, Real.pi_pos]
  have hS := sector_subset_leftFace hP he hr hloc hlohi hhi hgap
  obtain ⟨y2, hy2S, hy2⟩ := exists_sector_right hP hwE hr hlohi hlo
  exact face_eq_of_mem (leftFace_mem_faces hP hwE) (leftFace_mem_faces hP he) hy2 (hS hy2S)
theorem leftFace_faceSucc {V : Finset ℂ} {E : Finset (Sym2 ℂ)} (hP : EstablishedExternalResults.IsPlaneGraph V E)
    {d : ℂ × ℂ} (hd : d ∈ darts V E) :
    leftFace V E (faceSucc V E d).1 (faceSucc V E d).2 = leftFace V E d.1 d.2 :=
  leftFace_rotCw hP ((mem_darts hP).1 hd)
theorem leftFace_iterate {V : Finset ℂ} {E : Finset (Sym2 ℂ)} (hP : EstablishedExternalResults.IsPlaneGraph V E)
    {d : ℂ × ℂ} (hd : d ∈ darts V E) (n : ℕ) :
    leftFace V E ((faceSucc V E)^[n] d).1 ((faceSucc V E)^[n] d).2 = leftFace V E d.1 d.2 := by
  induction n with
  | zero => rfl
  | succ n ih =>
    rw [Function.iterate_succ_apply',
      leftFace_faceSucc hP ((faceSucc_mapsTo hP).iterate n hd), ih]
theorem leftFace_of_reach {V : Finset ℂ} {E : Finset (Sym2 ℂ)} (hP : EstablishedExternalResults.IsPlaneGraph V E)
    {d e : ℂ × ℂ} (hd : d ∈ darts V E) (h : Reach (faceSucc V E) d e) :
    leftFace V E e.1 e.2 = leftFace V E d.1 d.2 := by
  obtain ⟨n, rfl⟩ := h
  exact leftFace_iterate hP hd n
theorem exists_leftFace_of_near {V : Finset ℂ} {E : Finset (Sym2 ℂ)} (hP : EstablishedExternalResults.IsPlaneGraph V E)
    {v : ℂ} (hv : v ∈ V) (hdeg : (nbrs V E v).Nonempty) {r : ℝ} (hr : 0 < r)
    (hrV : ∀ x ∈ V, x ≠ v → r ≤ dist v x)
    (hloc : ∀ y ∈ Metric.ball v r, y ∈ EstablishedExternalResults.drawing V E → y = v ∨ ∃ x ∈ nbrs V E v, y ∈ segment ℝ v x)
    {y : ℂ} (hy : y ∈ Metric.ball v r) (hyv : y ≠ v) (hyd : y ∉ EstablishedExternalResults.drawing V E) :
    ∃ u ∈ nbrs V E v, y ∈ leftFace V E u v := by
  set N := nbrs V E v with hN
  set θ := Complex.arg (y - v) with hθ
  set ρ := ‖y - v‖ with hρ
  have hρ0 : 0 < ρ := norm_pos_iff.2 (sub_ne_zero.2 hyv)
  have hρr : ρ < r := by rw [hρ, ← dist_eq_norm]; exact Metric.mem_ball.1 hy
  have hypol : y = v + (ρ : ℂ) * Complex.exp (θ * Complex.I) := by
    rw [hρ, hθ, Complex.norm_mul_exp_arg_mul_I]
    ring
  have hθx : ∀ x ∈ N, ang v x ≠ θ := by
    intro x hx hxθ
    have hxV := (mem_nbrs.1 hx).1
    have hxv : x ≠ v := (ne_of_mem_edges hP (mem_nbrs.1 hx).2).symm
    have hle : ‖y - v‖ ≤ ‖x - v‖ := by
      have := hrV x hxV hxv
      rw [dist_comm, dist_eq_norm] at this
      linarith
    have hseg := mem_segment_of_ang_eq hle hxv (show Complex.arg (y - v) = ang v x by rw [hxθ])
    exact hyd (mem_drawing_of_mem_segment (mem_nbrs.1 hx).2 hseg)
  have hθl : -Real.pi < θ := Complex.neg_pi_lt_arg _
  have hθu : θ ≤ Real.pi := Complex.arg_le_pi _
  suffices hsuff : ∃ u ∈ N, ∃ lo hi θ' : ℝ, lo < hi ∧ θ' ∈ Set.Ioo lo hi ∧
      Complex.exp (θ' * Complex.I) = Complex.exp (θ * Complex.I) ∧
      Complex.exp (hi * Complex.I) = Complex.exp (ang v u * Complex.I) ∧
      (∀ x ∈ N, ∀ φ ∈ Set.Ioo lo hi,
        Complex.exp (φ * Complex.I) ≠ Complex.exp (ang v x * Complex.I)) by
    obtain ⟨u, hu, lo, hi, θ', hlohi, hθ', hexp, hhi, hgap⟩ := hsuff
    have he : s(u, v) ∈ E := by rw [Sym2.eq_swap]; exact (mem_nbrs.1 hu).2
    refine ⟨u, hu, sector_subset_leftFace hP he hr hloc hlohi hhi hgap ?_⟩
    rw [hypol, ← hexp]
    exact mem_sector hρ0 hρr hθ'
  by_cases hab : ∃ x ∈ N, θ < ang v x
  · obtain ⟨x0, hx0, hlt0⟩ := hab
    obtain ⟨u, hu, hmin⟩ := (N.filter (fun x => θ < ang v x)).exists_min_image (ang v)
      ⟨x0, Finset.mem_filter.2 ⟨hx0, hlt0⟩⟩
    obtain ⟨huN, hθu'⟩ := Finset.mem_filter.1 hu
    have hw := isCwSucc_rotCw huN
    rcases hw.2 with h | h
    · refine ⟨u, huN, ang v (rotCw V E v u), ang v u, θ, h.1, ⟨?_, hθu'⟩, rfl, rfl, gap_of_lt h.2⟩
      rcases lt_or_gt_of_ne (hθx _ hw.1) with hlt | hgt
      · exact hlt
      · exfalso
        have := hmin _ (Finset.mem_filter.2 ⟨hw.1, hgt⟩)
        linarith [h.1]
    · refine ⟨u, huN, ang v (rotCw V E v u), ang v u + 2 * Real.pi, θ + 2 * Real.pi, ?_, ⟨?_, ?_⟩,
        exp_add_two_pi θ, exp_add_two_pi _, gap_of_min h.1 h.2⟩
      · linarith [ang_le v (rotCw V E v u), ang_gt v u, Real.pi_pos]
      · linarith [ang_le v (rotCw V E v u)]
      · linarith
  · push Not at hab
    obtain ⟨x0, hx0⟩ := hdeg
    obtain ⟨u, huN, hmin⟩ := N.exists_min_image (ang v) ⟨x0, hx0⟩
    have hw := isCwSucc_rotCw huN
    rcases hw.2 with h | h
    · exfalso
      have := hmin _ hw.1
      linarith [h.1]
    · refine ⟨u, huN, ang v (rotCw V E v u), ang v u + 2 * Real.pi, θ, ?_, ⟨?_, ?_⟩, rfl,
        exp_add_two_pi _, gap_of_min h.1 h.2⟩
      · linarith [ang_le v (rotCw V E v u), ang_gt v u, Real.pi_pos]
      · rcases lt_or_gt_of_ne (hθx _ hw.1) with hlt | hgt
        · exact hlt
        · exact absurd (hab _ hw.1) (not_le.2 hgt)
      · linarith [ang_gt v u]
theorem numOrbits_subgraph {V V' : Finset ℂ} {E E' : Finset (Sym2 ℂ)} (hP : EstablishedExternalResults.IsPlaneGraph V E)
    (hP' : EstablishedExternalResults.IsPlaneGraph V' E') (hV : V' ⊆ V) (hE : E' ⊆ E) {P : Finset (ℂ × ℂ)}
    (hPdef : P = (darts V' E').filter (fun d => faceSucc V E d ∉ darts V' E'))
    (hPne : P.Nonempty)
    (hnew : ∀ x ∈ darts V E, x ∉ darts V' E' → ∃ p ∈ P, Reach (faceSucc V E) p x) :
    numOrbits (faceSucc V E) (darts V E) + 1 ≤
      numOrbits (faceSucc V' E') (darts V' E') + P.card := by
  have hDD : darts V' E' ⊆ darts V E := fun d hd => (mem_darts hP).2 (hE ((mem_darts hP').1 hd))
  refine numOrbits_splice hDD (faceSucc_mapsTo hP) (faceSucc_injOn hP) (faceSucc_mapsTo hP')
    (by rw [hPdef]; exact Finset.filter_subset _ _) hPne ?_ hnew
  intro x hx hxP
  have hσx : faceSucc V E x ∈ darts V' E' := by
    by_contra h
    exact hxP (by rw [hPdef]; exact Finset.mem_filter.2 ⟨hx, h⟩)
  have hxE : s(x.2, x.1) ∈ E' := by rw [Sym2.eq_swap]; exact (mem_darts hP').1 hx
  have hwE : s(x.2, rotCw V E x.2 x.1) ∈ E' := (mem_darts hP').1 hσx
  unfold faceSucc
  rw [rotCw_of_subgraph hP' hV hE hxE hwE]
theorem rotCw_ne_self {V : Finset ℂ} {E : Finset (Sym2 ℂ)} (hP : EstablishedExternalResults.IsPlaneGraph V E) {v u c : ℂ}
    (hu : u ∈ nbrs V E v) (hc : c ∈ nbrs V E v) (hcu : c ≠ u) : rotCw V E v u ≠ u := by
  intro h
  have h1 := isCwSucc_rotCw hu
  rw [h] at h1
  exact hcu (h1.eq_of_self (ang_injOn hP v) c hc)
theorem eq_of_not_mem_darts {V V' : Finset ℂ} {E : Finset (Sym2 ℂ)} {a b : ℂ} (hP : EstablishedExternalResults.IsPlaneGraph V E)
    (hP' : EstablishedExternalResults.IsPlaneGraph V' (E.erase s(a, b))) {x : ℂ × ℂ} (hx : x ∈ darts V E)
    (hx' : x ∉ darts V' (E.erase s(a, b))) : x = (a, b) ∨ x = (b, a) := by
  have h1 := (mem_darts hP).1 hx
  have h2 : s(x.1, x.2) = s(a, b) := by
    by_contra h
    exact hx' ((mem_darts hP').2 (Finset.mem_erase.2 ⟨h, h1⟩))
  rcases Sym2.eq_iff.1 h2 with ⟨h3, h4⟩ | ⟨h3, h4⟩
  · left
    exact Prod.ext h3 h4
  · right
    exact Prod.ext h3 h4
theorem numOrbits_erase_cycle {V : Finset ℂ} {E : Finset (Sym2 ℂ)} (hP : EstablishedExternalResults.IsPlaneGraph V E)
    {a b : ℂ} (hab : s(a, b) ∈ E)
    (hr : Relation.ReflTransGen (fun x y => s(x, y) ∈ E.erase s(a, b)) a b) :
    numOrbits (faceSucc V E) (darts V E) ≤
      numOrbits (faceSucc V (E.erase s(a, b))) (darts V (E.erase s(a, b))) + 1 := by
  have hP' : EstablishedExternalResults.IsPlaneGraph V (E.erase s(a, b)) := hP.mono subset_rfl (Finset.erase_subset _ _)
    (fun e he => hP.mem_V e (Finset.mem_erase.1 he).2)
  have hne : a ≠ b := ne_of_mem_edges hP hab
  obtain ⟨c, hc⟩ : ∃ c, s(a, c) ∈ E.erase s(a, b) := by
    rcases hr.cases_head with h | ⟨c, hc, -⟩
    · exact absurd h hne
    · exact ⟨c, hc⟩
  obtain ⟨c', hc'⟩ : ∃ c, s(b, c) ∈ E.erase s(a, b) := by
    rcases (EstablishedExternalResults.reach_symm hr).cases_head with h | ⟨c, hc, -⟩
    · exact absurd h hne.symm
    · exact ⟨c, hc⟩
  have hDD : darts V (E.erase s(a, b)) ⊆ darts V E := fun d hd =>
    (mem_darts hP).2 (Finset.erase_subset _ _ ((mem_darts hP').1 hd))
  have habD : (a, b) ∈ darts V E := (mem_darts hP).2 hab
  have hbaD : (b, a) ∈ darts V E := (mem_darts hP).2 (swap_mem_edges hab)
  have hnot : ∀ x : ℂ × ℂ, s(x.1, x.2) = s(a, b) → x ∉ darts V (E.erase s(a, b)) :=
    fun x hx h => (Finset.mem_erase.1 ((mem_darts hP').1 h)).1 hx
  obtain ⟨p, hpD, hp⟩ := faceSucc_surj hP habD
  obtain ⟨q, hqD, hq⟩ := faceSucc_surj hP hbaD
  have hpD' : p ∈ darts V (E.erase s(a, b)) := by
    by_contra hpn
    rcases eq_of_not_mem_darts hP hP' hpD hpn with h | h
    · have h5 := congrArg Prod.fst hp
      rw [h] at h5
      exact hne h5.symm
    · have h5 := congrArg Prod.snd hp
      rw [h] at h5
      have hbN : b ∈ nbrs V E a := mem_nbrs_of_mem hP hab
      have hcN : c ∈ nbrs V E a := mem_nbrs_of_mem hP (Finset.mem_erase.1 hc).2
      have hcb : c ≠ b := by
        rintro rfl
        exact (Finset.mem_erase.1 hc).1 rfl
      exact rotCw_ne_self hP hbN hcN hcb h5
  have hqD' : q ∈ darts V (E.erase s(a, b)) := by
    by_contra hqn
    rcases eq_of_not_mem_darts hP hP' hqD hqn with h | h
    · have h5 := congrArg Prod.snd hq
      rw [h] at h5
      have haN : a ∈ nbrs V E b := mem_nbrs_of_mem hP (swap_mem_edges hab)
      have hcN : c' ∈ nbrs V E b := mem_nbrs_of_mem hP (Finset.mem_erase.1 hc').2
      have hca : c' ≠ a := by
        rintro rfl
        exact (Finset.mem_erase.1 hc').1 Sym2.eq_swap
      exact rotCw_ne_self hP haN hcN hca h5
    · have h5 := congrArg Prod.fst hq
      rw [h] at h5
      exact hne h5
  set P := (darts V (E.erase s(a, b))).filter
    (fun d => faceSucc V E d ∉ darts V (E.erase s(a, b))) with hPdef
  have hpP : p ∈ P := Finset.mem_filter.2 ⟨hpD', by rw [hp]; exact hnot _ rfl⟩
  have hqP : q ∈ P := Finset.mem_filter.2 ⟨hqD', by rw [hq]; exact hnot _ Sym2.eq_swap⟩
  have hPsub : P ⊆ {p, q} := by
    intro d hd
    obtain ⟨hdD', hσd⟩ := Finset.mem_filter.1 hd
    have hdD := hDD hdD'
    rcases eq_of_not_mem_darts hP hP' (faceSucc_mapsTo hP hdD) hσd with h | h
    · exact Finset.mem_insert.2 (Or.inl (faceSucc_injOn hP hdD hpD (h.trans hp.symm)))
    · exact Finset.mem_insert.2 (Or.inr (Finset.mem_singleton.2
        (faceSucc_injOn hP hdD hqD (h.trans hq.symm))))
  have hcard : P.card ≤ 2 := (Finset.card_le_card hPsub).trans Finset.card_le_two
  have key := numOrbits_subgraph hP hP' subset_rfl (Finset.erase_subset _ _) hPdef ⟨p, hpP⟩
    (fun x hx hx' => by
      rcases eq_of_not_mem_darts hP hP' hx hx' with rfl | rfl
      · exact ⟨p, hpP, 1, hp⟩
      · exact ⟨q, hqP, 1, hq⟩)
  omega
theorem numOrbits_erase_leaf {V : Finset ℂ} {E : Finset (Sym2 ℂ)} (hP : EstablishedExternalResults.IsPlaneGraph V E)
    {v w c : ℂ} (hwv : s(w, v) ∈ E) (hleaf : ∀ e ∈ E, v ∈ e → e = s(w, v))
    (hc : s(w, c) ∈ E.erase s(w, v)) :
    numOrbits (faceSucc V E) (darts V E) ≤
      numOrbits (faceSucc (V.erase v) (E.erase s(w, v))) (darts (V.erase v) (E.erase s(w, v))) := by
  obtain ⟨-, -, hE0V, -, -⟩ := EstablishedExternalResults.leaf_data hP.mem_V hP.not_diag hwv hleaf
  have hP' : EstablishedExternalResults.IsPlaneGraph (V.erase v) (E.erase s(w, v)) :=
    hP.mono (Finset.erase_subset _ _) (Finset.erase_subset _ _) hE0V
  have hwv' : w ≠ v := ne_of_mem_edges hP hwv
  have hDD : darts (V.erase v) (E.erase s(w, v)) ⊆ darts V E := fun d hd =>
    (mem_darts hP).2 (Finset.erase_subset _ _ ((mem_darts hP').1 hd))
  have hnot : ∀ x : ℂ × ℂ, s(x.1, x.2) = s(w, v) → x ∉ darts (V.erase v) (E.erase s(w, v)) :=
    fun x hx h => (Finset.mem_erase.1 ((mem_darts hP').1 h)).1 hx
  have hvN : ∀ x ∈ nbrs V E v, x = w := by
    intro x hx
    have h1 := hleaf _ (mem_nbrs.1 hx).2 (Sym2.mem_mk_left _ _)
    rcases Sym2.eq_iff.1 h1 with ⟨h2, -⟩ | ⟨-, h3⟩
    · exact absurd h2.symm hwv'
    · exact h3
  have hwN : w ∈ nbrs V E v := mem_nbrs_of_mem hP (swap_mem_edges hwv)
  have hrotv : rotCw V E v w = w := rotCw_eq hP hwN (isCwSucc_of_subsingleton hwN hvN)
  have hσwv : faceSucc V E (w, v) = (v, w) := by
    unfold faceSucc
    rw [hrotv]
  have hwvD : (w, v) ∈ darts V E := (mem_darts hP).2 hwv
  obtain ⟨p, hpD, hp⟩ := faceSucc_surj hP hwvD
  have hpD' : p ∈ darts (V.erase v) (E.erase s(w, v)) := by
    by_contra hpn
    rcases eq_of_not_mem_darts hP hP' hpD hpn with h | h
    · have h5 := congrArg Prod.fst hp
      rw [h] at h5
      exact hwv' h5.symm
    · have h5 := congrArg Prod.snd hp
      rw [h] at h5
      have hvN' : v ∈ nbrs V E w := mem_nbrs_of_mem hP hwv
      have hcN : c ∈ nbrs V E w := mem_nbrs_of_mem hP (Finset.mem_erase.1 hc).2
      have hcv : c ≠ v := by
        rintro rfl
        exact (Finset.mem_erase.1 hc).1 rfl
      exact rotCw_ne_self hP hvN' hcN hcv h5
  set P := (darts (V.erase v) (E.erase s(w, v))).filter
    (fun d => faceSucc V E d ∉ darts (V.erase v) (E.erase s(w, v))) with hPdef
  have hpP : p ∈ P := Finset.mem_filter.2 ⟨hpD', by rw [hp]; exact hnot _ rfl⟩
  have hPsub : P ⊆ {p} := by
    intro d hd
    obtain ⟨hdD', hσd⟩ := Finset.mem_filter.1 hd
    have hdD := hDD hdD'
    rcases eq_of_not_mem_darts hP hP' (faceSucc_mapsTo hP hdD) hσd with h | h
    · exact Finset.mem_singleton.2 (faceSucc_injOn hP hdD hpD (h.trans hp.symm))
    · exfalso
      have h6 := faceSucc_injOn hP hdD hwvD (h.trans hσwv.symm)
      exact hnot (w, v) rfl (h6 ▸ hdD')
  have hcard : P.card ≤ 1 := (Finset.card_le_card hPsub).trans (Finset.card_singleton _).le
  have key := numOrbits_subgraph hP hP' (Finset.erase_subset _ _) (Finset.erase_subset _ _) hPdef
    ⟨p, hpP⟩ (fun x hx hx' => by
      rcases eq_of_not_mem_darts hP hP' hx hx' with rfl | rfl
      · exact ⟨p, hpP, 1, hp⟩
      · refine ⟨p, hpP, 2, ?_⟩
        show faceSucc V E (faceSucc V E p) = (v, w)
        rw [hp, hσwv])
  omega
theorem reach_of_numComps_eq_one {V : Finset ℂ} {E : Finset (Sym2 ℂ)} (hc : numComps V E = 1)
    {x y : ℂ} (hx : x ∈ V) (hy : y ∈ V) : Relation.ReflTransGen (fun a b => s(a, b) ∈ E) x y := by
  have h1 : compOf V E x ∈ compsOf V E := Finset.mem_image_of_mem _ hx
  have h2 : compOf V E y ∈ compsOf V E := Finset.mem_image_of_mem _ hy
  have h3 : compOf V E x = compOf V E y :=
    Finset.card_le_one.1 (by unfold numComps at hc; omega) _ h1 _ h2
  exact (compOf_eq_iff hy).1 h3
theorem numOrbits_add_card_le : ∀ (k : ℕ) {V : Finset ℂ} {E : Finset (Sym2 ℂ)}, E.card = k →
    EstablishedExternalResults.IsPlaneGraph V E → numComps V E = 1 → E.Nonempty →
    numOrbits (faceSucc V E) (darts V E) + V.card ≤ E.card + 2 := by
  intro k
  induction k using Nat.strong_induction_on with
  | _ k ih =>
  intro V E hk hP hc hne
  by_cases hcyc : ∃ a b, s(a, b) ∈ E ∧
      Relation.ReflTransGen (fun x y => s(x, y) ∈ E.erase s(a, b)) a b
  · obtain ⟨a, b, hab, hr⟩ := hcyc
    have hP' : EstablishedExternalResults.IsPlaneGraph V (E.erase s(a, b)) := hP.mono subset_rfl (Finset.erase_subset _ _)
      (fun e he => hP.mem_V e (Finset.mem_erase.1 he).2)
    have hne' : (E.erase s(a, b)).Nonempty := by
      rcases hr.cases_head with h | ⟨c, hc', -⟩
      · exact absurd h (ne_of_mem_edges hP hab)
      · exact ⟨_, hc'⟩
    have hc' : numComps V (E.erase s(a, b)) = 1 := by rw [numComps_erase_of_reach hr]; exact hc
    have hcard := Finset.card_erase_add_one hab
    have ih' := ih _ (by omega) rfl hP' hc' hne'
    have h1 := numOrbits_erase_cycle hP hab hr
    omega
  · push Not at hcyc
    have hF : EstablishedExternalResults.IsForestE E := fun a b hab => hcyc a b hab
    by_cases hk1 : E.card = 1
    · obtain ⟨e, he⟩ := Finset.card_eq_one.1 hk1
      induction e using Sym2.ind with
      | _ a b =>
      have hab : s(a, b) ∈ E := by rw [he]; exact Finset.mem_singleton_self _
      have hne : a ≠ b := ne_of_mem_edges hP hab
      have haV := hP.mem_V _ hab a (Sym2.mem_mk_left _ _)
      have hV : V ⊆ {a, b} := by
        intro x hx
        have hr := reach_of_numComps_eq_one hc haV hx
        have key : ∀ y, Relation.ReflTransGen (fun p q => s(p, q) ∈ E) a y → y = a ∨ y = b := by
          intro y hy
          induction hy with
          | refl => exact Or.inl rfl
          | tail _ hst _ =>
            rw [he, Finset.mem_singleton] at hst
            rcases Sym2.eq_iff.1 hst with ⟨-, h⟩ | ⟨-, h⟩
            · exact Or.inr h
            · exact Or.inl h
        rcases key x hr with rfl | rfl
        · exact Finset.mem_insert_self _ _
        · exact Finset.mem_insert_of_mem (Finset.mem_singleton_self _)
      have hVcard : V.card ≤ 2 := (Finset.card_le_card hV).trans Finset.card_le_two
      have hbN : ∀ x ∈ nbrs V E b, x = a := by
        intro x hx
        have h1 := (mem_nbrs.1 hx).2
        rw [he, Finset.mem_singleton] at h1
        rcases Sym2.eq_iff.1 h1 with ⟨h2, -⟩ | ⟨-, h3⟩
        · exact absurd h2.symm hne
        · exact h3
      have haN : a ∈ nbrs V E b := mem_nbrs_of_mem hP (swap_mem_edges hab)
      have hrot : rotCw V E b a = a := rotCw_eq hP haN (isCwSucc_of_subsingleton haN hbN)
      have hσ : faceSucc V E (a, b) = (b, a) := by
        unfold faceSucc
        rw [hrot]
      have hD : ∀ d ∈ darts V E, Reach (faceSucc V E) (a, b) d := by
        intro d hd
        have h1 := (mem_darts hP).1 hd
        rw [he, Finset.mem_singleton] at h1
        rcases Sym2.eq_iff.1 h1 with ⟨h2, h3⟩ | ⟨h2, h3⟩
        · exact ⟨0, Prod.ext h2.symm h3.symm⟩
        · exact ⟨1, by rw [Function.iterate_one, hσ]; exact Prod.ext h2.symm h3.symm⟩
      have h1 := numOrbits_le_one (faceSucc_mapsTo hP) (faceSucc_injOn hP)
        ((mem_darts hP).2 hab) hD
      omega
    · obtain ⟨v, w, -, hwv, hleaf⟩ :=
        EstablishedExternalResults.exists_leaf _ rfl hP.not_diag hF hne 0
      obtain ⟨hv, hw, hE0V, -, -⟩ :=
        EstablishedExternalResults.leaf_data hP.mem_V hP.not_diag hwv hleaf
      have hwv' : w ≠ v := ne_of_mem_edges hP hwv
      have hP' : EstablishedExternalResults.IsPlaneGraph (V.erase v) (E.erase s(w, v)) :=
        hP.mono (Finset.erase_subset _ _) (Finset.erase_subset _ _) hE0V
      have hsw : s(v, w) = s(w, v) := Sym2.eq_swap
      have hc' : numComps (V.erase v) (E.erase s(w, v)) = 1 := by
        have h1 := numComps_erase_leaf hP.mem_V hwv'.symm (hsw ▸ hwv)
          (fun e he hve => (hleaf e he hve).trans hsw.symm)
        rw [hsw] at h1
        rw [h1]
        exact hc
      have hcard := Finset.card_erase_add_one hwv
      have hcardV := Finset.card_erase_add_one hv
      have hne' : (E.erase s(w, v)).Nonempty := by
        rw [← Finset.card_pos]
        have : E.card ≠ 0 := Finset.card_ne_zero.2 hne
        omega
      obtain ⟨c, hcE⟩ : ∃ c, s(w, c) ∈ E.erase s(w, v) := by
        obtain ⟨e, he⟩ := hne'
        induction e using Sym2.ind with
        | _ x y =>
        have hx : x ∈ V.erase v := hE0V _ he x (Sym2.mem_mk_left _ _)
        have hy : y ∈ V.erase v := hE0V _ he y (Sym2.mem_mk_right _ _)
        have hxy : x ≠ y := ne_of_mem_edges hP' he
        by_cases hxw : x = w
        · rcases (reach_of_numComps_eq_one hc' hw hy).cases_head with h | ⟨c, hc1, -⟩
          · exact absurd (hxw.trans h) hxy
          · exact ⟨c, hc1⟩
        · rcases (reach_of_numComps_eq_one hc' hw hx).cases_head with h | ⟨c, hc1, -⟩
          · exact absurd h.symm hxw
          · exact ⟨c, hc1⟩
      have ih' := ih _ (by omega) rfl hP' hc' hne'
      have h1 := numOrbits_erase_leaf hP hwv hleaf hcE
      omega
theorem exists_dart_of_face {V : Finset ℂ} {E : Finset (Sym2 ℂ)} (hP : EstablishedExternalResults.IsPlaneGraph V E)
    (hE : E.Nonempty) {f : Set ℂ} (hf : f ∈ EstablishedExternalResults.faces V E) :
    ∃ d ∈ darts V E, leftFace V E d.1 d.2 = f := by
  by_cases h : ∃ g ∈ EstablishedExternalResults.faces V E, g ≠ f
  · obtain ⟨g, hg, hgf⟩ := h
    obtain ⟨p, hpg⟩ := face_nonempty hg
    have hpd : p ∉ EstablishedExternalResults.drawing V E := face_subset_compl' hg hpg
    have hpf : p ∉ f := fun hpf => hgf (face_eq_of_mem hg hf hpg hpf)
    have hnf := EstablishedExternalResults.not_forest_bdryEdges hP hf hpd hpf
    obtain ⟨e, he⟩ : (EstablishedExternalResults.bdryEdges E f).Nonempty := by
      rw [Finset.nonempty_iff_ne_empty]
      intro h0
      rw [h0] at hnf
      exact hnf (fun a b hab => absurd hab (Finset.notMem_empty _))
    have heE : e ∈ E := (Finset.mem_filter.1 he).1
    induction e using Sym2.ind with
    | _ a b =>
    rcases (mem_bdryEdges_iff hP heE hf).1 he with h1 | h1
    · exact ⟨(a, b), (mem_darts hP).2 heE, h1⟩
    · exact ⟨(b, a), (mem_darts hP).2 (swap_mem_edges heE), h1⟩
  · push Not at h
    obtain ⟨e, he⟩ := hE
    induction e using Sym2.ind with
    | _ a b =>
    exact ⟨(a, b), (mem_darts hP).2 he, h _ (leftFace_mem_faces hP he)⟩
noncomputable def faceDart (V : Finset ℂ) (E : Finset (Sym2 ℂ)) (f : Set ℂ) : ℂ × ℂ :=
  Classical.epsilon (fun d => d ∈ darts V E ∧ leftFace V E d.1 d.2 = f)
theorem faceDart_spec {V : Finset ℂ} {E : Finset (Sym2 ℂ)} (hP : EstablishedExternalResults.IsPlaneGraph V E)
    (hE : E.Nonempty) {f : Set ℂ} (hf : f ∈ EstablishedExternalResults.faces V E) :
    faceDart V E f ∈ darts V E ∧ leftFace V E (faceDart V E f).1 (faceDart V E f).2 = f :=
  Classical.epsilon_spec (exists_dart_of_face hP hE hf)
theorem numOrbits_eq_and_reach {V : Finset ℂ} {E : Finset (Sym2 ℂ)} (hP : EstablishedExternalResults.IsPlaneGraph V E)
    (hc : numComps V E = 1) (hE : E.Nonempty) :
    numOrbits (faceSucc V E) (darts V E) = (EstablishedExternalResults.faces V E).ncard ∧
      ∀ d ∈ darts V E, ∀ d' ∈ darts V E, leftFace V E d.1 d.2 = leftFace V E d'.1 d'.2 →
        Reach (faceSucc V E) d d' := by
  have hfin := EstablishedExternalResults.faces_finite hP
  set F := hfin.toFinset with hF
  set φ : Set ℂ → Finset (ℂ × ℂ) := fun f => orbitIn (faceSucc V E) (darts V E) (faceDart V E f)
    with hφ
  have hφmem : ∀ f ∈ F, ∃ d ∈ darts V E, orbitIn (faceSucc V E) (darts V E) d = φ f :=
    fun f hf => ⟨_, (faceDart_spec hP hE (hfin.mem_toFinset.1 hf)).1, rfl⟩
  have hφinj : Set.InjOn φ F := by
    intro f hf g hg h
    have hf' := faceDart_spec hP hE (hfin.mem_toFinset.1 hf)
    have hg' := faceDart_spec hP hE (hfin.mem_toFinset.1 hg)
    have hr := reach_of_orbitIn_eq hg'.1 h
    rw [← hf'.2, ← hg'.2]
    exact (leftFace_of_reach hP hf'.1 hr).symm
  have hcardF : F.card = (EstablishedExternalResults.faces V E).ncard := (Set.ncard_eq_toFinset_card _ hfin).symm
  have h1 : F.card ≤ numOrbits (faceSucc V E) (darts V E) := card_le_numOrbits hφinj hφmem
  have h2 := numOrbits_add_card_le _ rfl hP hc hE
  have h3 := euler_ineq_of_numComps_eq_one hP hc
  have hle : numOrbits (faceSucc V E) (darts V E) ≤ F.card := by omega
  refine ⟨by omega, fun d hd d' hd' h => ?_⟩
  have horb : ∀ e ∈ darts V E, orbitIn (faceSucc V E) (darts V E) e = φ (leftFace V E e.1 e.2) := by
    intro e he
    obtain ⟨g, hg, hgeq⟩ := exists_label_of_numOrbits_le hφinj hφmem hle he
    have hg' := faceDart_spec hP hE (hfin.mem_toFinset.1 hg)
    have hr : Reach (faceSucc V E) e (faceDart V E g) := reach_of_orbitIn_eq hg'.1 hgeq.symm
    have hlf := leftFace_of_reach hP he hr
    rw [hg'.2] at hlf
    rw [← hgeq, hlf]
  have h4 := horb d hd
  rw [h, ← horb d' hd'] at h4
  exact reach_of_orbitIn_eq hd' h4
end Erdos99Lean
end

section -- E99Hoop.Cert.EStage
open Real
namespace E99Hoop.PairCert
namespace Tab
set_option maxRecDepth 10000 in
theorem abs_sin_add_cos (x : ℝ) : |Real.sin x| + |Real.cos x| ≤ 3 / 2 := by
  have h := Real.sin_sq_add_cos_sq x
  rw [← sq_abs (Real.sin x), ← sq_abs (Real.cos x)] at h
  nlinarith [sq_nonneg (|Real.sin x| - |Real.cos x|), abs_nonneg (Real.sin x), abs_nonneg (Real.cos x)]
set_option maxRecDepth 10000 in
noncomputable def zt (R : ℝ) : ℝ := 4 * π * R / √3 / 8
set_option maxRecDepth 10000 in
theorem zt_bd {R : ℝ} (h0 : 1 / 2 ≤ R) (h1 : R ≤ 1) : 0 ≤ zt R ∧ zt R ≤ 906903 / 1000000 := by
  have p1 := Real.pi_lt_d4
  have p0 := Real.pi_pos
  have s : (173205 : ℝ) / 100000 ≤ √3 := Real.le_sqrt_of_sq_le (by norm_num)
  have s0 : 0 < √3 := by positivity
  unfold zt
  refine ⟨by positivity, ?_⟩
  rw [div_div, div_le_iff₀ (by positivity)]
  nlinarith
set_option maxRecDepth 10000 in
theorem w_err {S x1 x2 f g R φ t : ℝ} (hS : 2 ^ 24 ≤ S) (h0 : 1 / 2 ≤ R) (h1 : R ≤ 1) (e1 : |x1 - 2 * S * zt R * Real.cos φ| ≤ 1) (e2 : |x2 - 2 * S * zt R * Real.sin φ| ≤ 1)
    (hf : |f - S * Real.sin t| ≤ 1) (hg : |g - S * Real.cos t| ≤ 1) : |(x1 * f + x2 * g) / (2 * S) - S * (zt R * Real.sin (t + φ))| ≤ 5 / 2 := by
  obtain ⟨z0, z1⟩ := zt_bd h0 h1
  have S0 : 0 < S := lt_of_lt_of_le (by norm_num) hS
  have a1 := abs_sin_add_cos t
  have a2 := abs_sin_add_cos φ
  set z := zt R
  have e : (x1 * f + x2 * g) / (2 * S) - S * (z * Real.sin (t + φ)) =
      ((x1 - 2 * S * z * Real.cos φ) * f + (x2 - 2 * S * z * Real.sin φ) * g + 2 * S * z * (Real.cos φ * (f - S * Real.sin t) + Real.sin φ * (g - S * Real.cos t))) / (2 * S) := by
    rw [Real.sin_add]; field_simp; ring
  have b1 : |f| ≤ S * |Real.sin t| + 1 := by
    have := abs_add_le (f - S * Real.sin t) (S * Real.sin t)
    rw [sub_add_cancel, abs_mul, abs_of_pos S0] at this; linarith
  have b2 : |g| ≤ S * |Real.cos t| + 1 := by
    have := abs_add_le (g - S * Real.cos t) (S * Real.cos t)
    rw [sub_add_cancel, abs_mul, abs_of_pos S0] at this; linarith
  have c1 : |(x1 - 2 * S * z * Real.cos φ) * f| ≤ |f| := by rw [abs_mul]; exact mul_le_of_le_one_left (abs_nonneg _) e1
  have c2 : |(x2 - 2 * S * z * Real.sin φ) * g| ≤ |g| := by rw [abs_mul]; exact mul_le_of_le_one_left (abs_nonneg _) e2
  have c3 : |Real.cos φ * (f - S * Real.sin t)| ≤ |Real.cos φ| := by rw [abs_mul]; exact mul_le_of_le_one_right (abs_nonneg _) hf
  have c4 : |Real.sin φ * (g - S * Real.cos t)| ≤ |Real.sin φ| := by rw [abs_mul]; exact mul_le_of_le_one_right (abs_nonneg _) hg
  have c5 : |2 * S * z * (Real.cos φ * (f - S * Real.sin t) + Real.sin φ * (g - S * Real.cos t))| ≤ 2 * S * z * (3 / 2) := by
    rw [abs_mul, abs_of_nonneg (by positivity : 0 ≤ 2 * S * z)]
    exact mul_le_mul_of_nonneg_left ((abs_add_le _ _).trans (by linarith)) (by positivity)
  have c6 : 2 * S * z * (3 / 2) ≤ 2 * S * (13604 / 10000) := by nlinarith
  rw [e, abs_div, abs_of_pos (by positivity : 0 < 2 * S), div_le_iff₀ (by positivity)]
  refine ((abs_add_le _ _).trans (add_le_add (abs_add_le _ _) le_rfl)).trans ?_
  have c7 : S * |Real.sin t| + S * |Real.cos t| ≤ S * (3 / 2) := by rw [← mul_add]; exact mul_le_mul_of_nonneg_left a1 S0.le
  linarith
set_option maxRecDepth 10000 in
theorem norm_exp_sub (a b : ℝ) : ‖Complex.exp ((a : ℝ) * Complex.I) - Complex.exp ((b : ℝ) * Complex.I)‖ ≤ |a - b| := by
  have e : Complex.exp ((a : ℝ) * Complex.I) - Complex.exp ((b : ℝ) * Complex.I) =
      ((Real.cos a - Real.cos b : ℝ) : ℂ) + ((Real.sin a - Real.sin b : ℝ) : ℂ) * Complex.I := by
    rw [Complex.exp_mul_I, Complex.exp_mul_I, ← Complex.ofReal_cos, ← Complex.ofReal_sin, ← Complex.ofReal_cos, ← Complex.ofReal_sin]
    push_cast; ring
  rw [e]
  refine norm_le_of_sq (abs_nonneg _) ?_
  rw [sq_abs]
  have h := Real.one_sub_sq_div_two_le_cos (x := a - b)
  rw [Real.cos_sub] at h
  nlinarith [Real.sin_sq_add_cos_sq a, Real.sin_sq_add_cos_sq b]
set_option maxRecDepth 10000 in
theorem one_small {R a b θ : ℝ} (h0 : 1 / 2 ≤ R) (h1 : R ≤ 1) (ha : |a - zt R * Real.sin (θ + 2 * π / 3)| ≤ 1 / 1000000) (hb : |b - zt R * Real.sin θ| ≤ 1 / 1000000) :
    pwB a + pwB b ≤ 2360 := by
  obtain ⟨z0, z1⟩ := zt_bd h0 h1
  have key : |a| ≤ 786 / 1000 ∨ |b| ≤ 786 / 1000 := by
    by_contra hc
    push Not at hc
    obtain ⟨c1, c2⟩ := hc
    set z := zt R
    set s := Real.sin (θ + 2 * π / 3) with hs
    set t := Real.sin θ with ht
    have m : ∀ {x y : ℝ}, 786 / 1000 < |x| → |x - z * y| ≤ 1 / 1000000 → 8666 / 10000 < |y| := by
      intro x y hx hy
      have k := abs_add_le (x - z * y) (z * y)
      rw [sub_add_cancel, abs_mul, abs_of_nonneg z0] at k
      by_contra hn
      push Not at hn
      have := mul_le_mul z1 hn (abs_nonneg y) (by norm_num)
      linarith
    have d1 := m c1 ha
    have d2 := m c2 hb
    have e : s ^ 2 + s * t + t ^ 2 = 3 / 4 := by
      have e1 : s = -t / 2 + √3 / 2 * Real.cos θ := by
        rw [hs, Real.sin_add, show 2 * π / 3 = π - π / 3 by ring, Real.cos_pi_sub, Real.sin_pi_sub, Real.cos_pi_div_three, Real.sin_pi_div_three]; ring
      have e2 := Real.sin_sq_add_cos_sq θ
      have e3 : √3 ^ 2 = 3 := Real.sq_sqrt (by norm_num)
      rw [e1]
      rw [← ht] at e2
      linear_combination (3 / 4 : ℝ) * e2 + (1 / 4 * Real.cos θ ^ 2) * e3
    have e4 : -(|s| * |t|) ≤ s * t := by rw [← abs_mul]; exact neg_abs_le _
    have e5 : (8666 / 10000 : ℝ) * (8666 / 10000) ≤ |s| * |t| := mul_le_mul d1.le d2.le (by norm_num) (abs_nonneg _)
    nlinarith [sq_nonneg (|s| - |t|), sq_abs s, sq_abs t]
  have pa := pwB_le a
  have pb := pwB_le b
  rcases key with h | h
  · have : pwB a = 620 := by unfold pwB; rw [if_pos h]
    linarith
  · have : pwB b = 620 := by unfold pwB; rw [if_pos h]
    linarith
section
variable {su : ℕ} {cs sn : List ℕ} {cl sl : ℤ} {M : ℕ}
set_option maxRecDepth 10000 in
theorem pow_true (h : CoefOK su cs sn cl sl M) {W : ℤ} {w : ℝ} (hW : |(W : ℝ) / 2 ^ su| ≤ 907 / 1000) (hw : |(W : ℝ) - 2 ^ su * w| ≤ 3) {k : ℕ} (hk : k < 5) :
    ‖cx (powI su cs sn cl sl W k) - ((2 ^ su : ℝ) : ℂ) * Complex.exp ((8 * k * w : ℝ) * Complex.I)‖ ≤ pwB ((W : ℝ) / 2 ^ su) + 96 := by
  have S0 : (0 : ℝ) < 2 ^ su := by positivity
  have h1 := pow_err h hW k hk
  have eS : ((2 : ℂ) ^ su) = ((2 ^ su : ℝ) : ℂ) := by rw [Complex.ofReal_pow, Complex.ofReal_ofNat]
  rw [eS] at h1
  generalize powI su cs sn cl sl W k = z at h1 ⊢
  have h2 := norm_exp_sub (8 * k * ((W : ℝ) / 2 ^ su)) (8 * k * w)
  have e : cx z - ((2 ^ su : ℝ) : ℂ) * Complex.exp ((8 * k * w : ℝ) * Complex.I) = (cx z - ((2 ^ su : ℝ) : ℂ) * Complex.exp ((8 * k * ((W : ℝ) / 2 ^ su) : ℝ) * Complex.I)) +
      ((2 ^ su : ℝ) : ℂ) * (Complex.exp ((8 * k * ((W : ℝ) / 2 ^ su) : ℝ) * Complex.I) - Complex.exp ((8 * k * w : ℝ) * Complex.I)) := by ring
  rw [e]
  refine (norm_add_le _ _).trans (add_le_add h1 ?_)
  rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg S0.le]
  refine (mul_le_mul_of_nonneg_left h2 S0.le).trans ?_
  have e2 : (2 : ℝ) ^ su * |8 * k * ((W : ℝ) / 2 ^ su) - 8 * k * w| = 8 * k * |(W : ℝ) - 2 ^ su * w| := by
    have e3 : (8 : ℝ) * k * ((W : ℝ) / 2 ^ su) - 8 * k * w = 8 * k * ((W : ℝ) - 2 ^ su * w) / 2 ^ su := by field_simp
    rw [e3, abs_div, abs_of_pos S0, abs_mul, abs_of_nonneg (by positivity : (0 : ℝ) ≤ 8 * k)]
    field_simp
  rw [e2]
  have k4 : (k : ℝ) ≤ 4 := by exact_mod_cast (by omega : k ≤ 4)
  have := mul_le_mul (by linarith : (8 : ℝ) * k ≤ 32) hw (abs_nonneg _) (by norm_num)
  linarith
set_option maxRecDepth 10000 in
theorem pow_nrm (h : CoefOK su cs sn cl sl M) {W : ℤ} (hW : |(W : ℝ) / 2 ^ su| ≤ 907 / 1000) {k : ℕ} (hk : k < 5) :
    Nrm su (powI su cs sn cl sl W k).1 (powI su cs sn cl sl W k).2 := by
  have h1 := (pow_norm h hW hk).1
  have hS := S_big h.su_lo
  generalize powI su cs sn cl sl W k = z at h1 ⊢
  unfold cx at h1
  rw [show ((z.1 : ℤ) : ℂ) = ((z.1 : ℝ) : ℂ) by push_cast; rfl, show ((z.2 : ℤ) : ℂ) = ((z.2 : ℝ) : ℂ) by push_cast; rfl, Complex.norm_add_mul_I] at h1
  have h2 := (Real.sqrt_le_iff.1 h1).2
  have h3 : (4 : ℝ) * ((z.1 : ℝ) ^ 2 + (z.2 : ℝ) ^ 2) ≤ 5 * (2 ^ su * 2 ^ su) := by nlinarith
  unfold Nrm; exact_mod_cast h3
end
set_option maxRecDepth 10000 in
theorem cx_sg (w : Wave) {S N x : ℝ} {z : ℤ × ℤ} (h : ‖cx z - (S : ℂ) * Complex.exp ((x : ℝ) * Complex.I)‖ ≤ N) :
    ‖cx (z.1, w.sg * z.2) - (S : ℂ) * Complex.exp (((w.sg : ℝ) * x : ℝ) * Complex.I)‖ ≤ N := by
  unfold Wave.sg; split_ifs
  · simpa using h
  · have e : cx (z.1, (-1) * z.2) - (S : ℂ) * Complex.exp ((((-1 : ℤ) : ℝ) * x : ℝ) * Complex.I) = (starRingEnd ℂ) (cx z - (S : ℂ) * Complex.exp ((x : ℝ) * Complex.I)) := by
      rw [map_sub, map_mul, ← Complex.exp_conj]
      simp [cx]
    rw [e, Complex.norm_conj]; exact h
set_option maxRecDepth 10000 in
theorem eD_err {P : Par} (hP : P.Good) (w : Wave) {x y : ℤ × ℤ} {A B a b : ℝ} (hx : ‖cx x - ((2 ^ P.su : ℝ) : ℂ) * Complex.exp ((a : ℝ) * Complex.I)‖ ≤ A)
    (hy : ‖cx y - ((2 ^ P.su : ℝ) : ℂ) * Complex.exp ((b : ℝ) * Complex.I)‖ ≤ B) (A0 : 0 ≤ A) (A1 : A ≤ 1836) (B1 : B ≤ 1836) (AB : A + B ≤ 2552) :
    |((eD P w x y).1 : ℝ) - 2 ^ P.se * Real.cos (a + w.sg * b)| ≤ 1 / 2 + 2 ^ P.se * (2560 / 2 ^ P.su) ∧
      |((eD P w x y).2 : ℝ) - 2 ^ P.se * Real.sin (a + w.sg * b)| ≤ 1 / 2 + 2 ^ P.se * (2560 / 2 ^ P.su) := by
  have hs := hP.su_lo
  have h2 := hP.se_hi
  have hS := S_big hs
  have S0 : (0 : ℝ) < 2 ^ P.su := by positivity
  have E0 : (0 : ℝ) < 2 ^ P.se := by positivity
  have p := prod_err S0 A0 (Complex.norm_exp_ofReal_mul_I a) (Complex.norm_exp_ofReal_mul_I ((w.sg : ℝ) * b)) hx (cx_sg w hy)
  have p2 : A * B / 2 ^ P.su ≤ 1 := by
    rw [div_le_iff₀ S0]
    have B0 : 0 ≤ B := (norm_nonneg _).trans hy
    have : A * B ≤ 1836 * 1836 := mul_le_mul A1 B1 B0 (by norm_num)
    linarith
  have p3 := p.trans (by linarith : A + B + A * B / 2 ^ P.su ≤ 2560)
  set S : ℝ := 2 ^ P.su
  set zr : ℤ := x.1 * y.1 - w.sg * (x.2 * y.2) with hzr
  set zi : ℤ := x.2 * y.1 + w.sg * (x.1 * y.2) with hzi
  have e : cx x * cx (y.1, w.sg * y.2) / (S : ℂ) - (S : ℂ) * (Complex.exp ((a : ℝ) * Complex.I) * Complex.exp (((w.sg : ℝ) * b : ℝ) * Complex.I)) =
      (((zr : ℝ) / S - S * Real.cos (a + w.sg * b) : ℝ) : ℂ) + (((zi : ℝ) / S - S * Real.sin (a + w.sg * b) : ℝ) : ℂ) * Complex.I := by
    rw [← Complex.exp_add, ← add_mul, ← Complex.ofReal_add, Complex.exp_mul_I, ← Complex.ofReal_cos, ← Complex.ofReal_sin, hzr, hzi]
    simp only [cx]
    push_cast
    linear_combination ((x.2 : ℂ) * (w.sg * y.2) / (S : ℂ)) * Complex.I_sq
  rw [e] at p3
  have r1 := (Complex.abs_re_le_norm _).trans p3
  have r2 := (Complex.abs_im_le_norm _).trans p3
  rw [Complex.add_re, Complex.ofReal_re, Complex.re_ofReal_mul, Complex.I_re, mul_zero, add_zero] at r1
  rw [Complex.add_im, Complex.ofReal_im, Complex.im_ofReal_mul, Complex.I_im, mul_one, zero_add] at r2
  have fin : ∀ (z : ℤ) (v : ℝ), |(z : ℝ) / S - S * v| ≤ 2560 → |(mE P z : ℝ) - 2 ^ P.se * v| ≤ 1 / 2 + 2 ^ P.se * (2560 / S) := by
    intro z v hv
    have m := floor_err z (k := 2 * P.su - P.se) (by omega)
    have e1 : (2 : ℝ) ^ (2 * P.su - P.se) * 2 ^ P.se = S * S := by
      rw [← pow_add, show 2 * P.su - P.se + P.se = P.su + P.su by omega, pow_add]
    have q0 : (0 : ℝ) < 2 ^ (2 * P.su - P.se) := by positivity
    have e2 : (z : ℝ) / 2 ^ (2 * P.su - P.se) = 2 ^ P.se * ((z : ℝ) / S / S) := by
      rw [div_div, ← e1]; field_simp
    have e3 : 2 ^ P.se * ((z : ℝ) / S / S) - 2 ^ P.se * v = 2 ^ P.se * (((z : ℝ) / S - S * v) / S) := by field_simp
    have e4 : |2 ^ P.se * (((z : ℝ) / S - S * v) / S)| ≤ 2 ^ P.se * (2560 / S) := by
      rw [abs_mul, abs_of_pos E0, abs_div, abs_of_pos S0]
      exact mul_le_mul_of_nonneg_left (div_le_div_of_nonneg_right hv S0.le) E0.le
    rw [e2] at m
    unfold mE
    rw [← e3] at e4
    rw [abs_le] at m e4 ⊢
    constructor <;> linarith [m.1, m.2, e4.1, e4.2]
  exact ⟨fin zr _ r1, fin zi _ r2⟩
set_option maxRecDepth 10000 in
theorem powOK_rows {P : Par} {G : Glob} {M : ℕ} (hP : P.Good) (h : PowOK P G M) : ∃ cv sv : ℤ, RowsOK P G.cs G.sn G.cl G.sl G.one G.zero cv sv M := by
  obtain ⟨cv, c1, c2⟩ := h.cl
  obtain ⟨sv, s1, s2⟩ := h.sl
  exact ⟨cv, sv, ⟨⟨hP.su_lo, h.cs_len, h.sn_len, h.cs, h.sn, c1, s1, h.M_lo, h.taylor⟩, c2, s2, h.one, IsPack.congr h.zero fun _ _ => (zero_add _).symm⟩⟩
set_option maxRecDepth 10000 in
theorem sin_third {c k z l : ℕ} (hc : 0 < c) (hk : 0 < k) (φ : ℝ) :
    Real.sin (2 * π * ((c * ((z + k) % (3 * k)) + l : ℕ) : ℝ) / ((c * (3 * k) : ℕ) : ℝ) + φ) = Real.sin (2 * π * ((c * z + l : ℕ) : ℝ) / ((c * (3 * k) : ℕ) : ℝ) + φ + 2 * π / 3) := by
  have h := Nat.mod_add_div (z + k) (3 * k)
  set r := (z + k) % (3 * k)
  set q := (z + k) / (3 * k)
  have c0 : (c : ℝ) ≠ 0 := by exact_mod_cast hc.ne'
  have k0 : (k : ℝ) ≠ 0 := by exact_mod_cast hk.ne'
  have h' : (r : ℝ) = z + k - 3 * k * q := by
    have : (r : ℝ) + 3 * k * q = z + k := by exact_mod_cast h
    linarith
  have e : 2 * π * ((c * r + l : ℕ) : ℝ) / ((c * (3 * k) : ℕ) : ℝ) + φ = 2 * π * ((c * z + l : ℕ) : ℝ) / ((c * (3 * k) : ℕ) : ℝ) + φ + 2 * π / 3 - (q : ℕ) * (2 * π) := by
    push_cast; rw [h']; field_simp; ring
  rw [e, Real.sin_sub_nat_mul_two_pi]
end Tab
open Tab in
set_option maxRecDepth 10000 in
theorem eStage : EStage 2560 := by
  intro P G M R o hP hG R0 R1 hO _ hg5 hgq
  obtain ⟨cv, sv, hR⟩ := powOK_rows hP hG
  obtain ⟨f, f1, f2⟩ := hG.sinT
  obtain ⟨g, g1, g2⟩ := hG.cosT
  obtain ⟨o1, o2⟩ := hO
  have co := hR.coef
  have hs := hP.su_lo
  have hS := S_big hs
  have S0 : (0 : ℝ) < 2 ^ P.su := by positivity
  have hc := Par.Good.c_pos hP
  obtain ⟨k, hk⟩ := hP.nc_three
  have hnc := hP.nc_pos
  have k0 : 0 < k := by omega
  have hk3 : P.con.nc3 = k := by rw [Par.con_nc3, hk]; omega
  obtain ⟨z0, z1⟩ := zt_bd R0 R1
  set φ : ℝ := ang o.f with hφ
  set θ : ℕ → ℝ := fun j => 2 * π * j / P.n + φ with hθ
  set W : ℕ → ℤ := wD P o.x1 o.x2 f g with hW
  have o1' : |(o.x1 : ℝ) - 2 * 2 ^ P.su * zt R * Real.cos φ| ≤ 1 := by
    have : (2 : ℝ) ^ (P.su + 1) * (4 * π * R / √3 / 8) = 2 * 2 ^ P.su * zt R := by rw [pow_succ]; unfold zt; ring
    rw [this] at o1; exact o1
  have o2' : |(o.x2 : ℝ) - 2 * 2 ^ P.su * zt R * Real.sin φ| ≤ 1 := by
    have : (2 : ℝ) ^ (P.su + 1) * (4 * π * R / √3 / 8) = 2 * 2 ^ P.su * zt R := by rw [pow_succ]; unfold zt; ring
    rw [this] at o2; exact o2
  have we : ∀ j < P.n, |((o.x1 : ℝ) * f j + o.x2 * g j) / (2 * 2 ^ P.su) - 2 ^ P.su * (zt R * Real.sin (θ j))| ≤ 5 / 2 := fun j hj =>
    w_err hS R0 R1 o1' o2' (f2 j hj) (g2 j hj)
  have wS : ∀ j : ℕ, |zt R * Real.sin (θ j)| ≤ 906903 / 1000000 := by
    intro j
    rw [abs_mul, abs_of_nonneg z0]
    exact (mul_le_of_le_one_right z0 (Real.abs_sin_le_one _)).trans z1
  have w3 : ∀ j < P.n, |(W j : ℝ) - 2 ^ P.su * (zt R * Real.sin (θ j))| ≤ 3 := by
    intro j hj
    have m := floor_err ((o.x1 : ℤ) * f j + o.x2 * g j) (k := P.su + 1) (Nat.succ_pos _)
    have e : (((o.x1 : ℤ) * f j + o.x2 * g j : ℤ) : ℝ) / 2 ^ (P.su + 1) = ((o.x1 : ℝ) * f j + o.x2 * g j) / (2 * 2 ^ P.su) := by push_cast; rw [pow_succ]; ring
    rw [e] at m
    have w := we j hj
    have : (W j : ℝ) = ((((o.x1 : ℤ) * f j + o.x2 * g j + 2 ^ (P.su + 1 - 1)) / 2 ^ (P.su + 1) : ℤ) : ℝ) := rfl
    rw [this]
    rw [abs_le] at m w ⊢
    constructor <;> linarith [m.1, m.2, w.1, w.2]
  have wy : ∀ j < P.n, |(W j : ℝ) / 2 ^ P.su - zt R * Real.sin (θ j)| ≤ 1 / 1000000 := by
    intro j hj
    have e : (W j : ℝ) / 2 ^ P.su - zt R * Real.sin (θ j) = ((W j : ℝ) - 2 ^ P.su * (zt R * Real.sin (θ j))) / 2 ^ P.su := by field_simp
    rw [e, abs_div, abs_of_pos S0, div_le_iff₀ S0]
    have := w3 j hj; linarith
  have w9 : ∀ j < P.n, |(W j : ℝ) / 2 ^ P.su| ≤ 907 / 1000 := by
    intro j hj
    have a := wy j hj
    have b := wS j
    rw [abs_le] at a b ⊢
    constructor <;> linarith [a.1, a.2, b.1, b.2]
  have hb : ∀ j < P.n, |(o.x1 : ℤ) * f j + o.x2 * g j| ≤ 3 * (2 ^ P.su * 2 ^ P.su) := by
    intro j hj
    have a := we j hj
    have b := wS j
    have h : |(o.x1 : ℝ) * f j + o.x2 * g j| ≤ 3 * (2 ^ P.su * 2 ^ P.su) := by
      have e : (o.x1 : ℝ) * f j + o.x2 * g j = 2 * 2 ^ P.su * ((((o.x1 : ℝ) * f j + o.x2 * g j) / (2 * 2 ^ P.su) - 2 ^ P.su * (zt R * Real.sin (θ j))) +
          2 ^ P.su * (zt R * Real.sin (θ j))) := by field_simp; ring
      rw [e, abs_mul, abs_of_pos (by positivity : (0 : ℝ) < 2 * 2 ^ P.su)]
      have b' : |2 ^ P.su * (zt R * Real.sin (θ j))| ≤ 2 ^ P.su * (906903 / 1000000) := by
        rw [abs_mul, abs_of_pos S0]; exact mul_le_mul_of_nonneg_left b S0.le
      have c := (abs_add_le (((o.x1 : ℝ) * f j + o.x2 * g j) / (2 * 2 ^ P.su) - 2 ^ P.su * (zt R * Real.sin (θ j))) (2 ^ P.su * (zt R * Real.sin (θ j)))).trans
        (add_le_add a b')
      have := mul_le_mul_of_nonneg_left c (by positivity : (0 : ℝ) ≤ 2 * 2 ^ P.su)
      nlinarith
    exact_mod_cast h
  set wc := wChunks P.con G.sinT G.cosT o.x1 o.x2 with hwc
  have wl : wc.length = P.nc := wChunks_length _ _ _ _ _
  set pf := powers P.con G.cs G.sn G.cl G.sl G.one G.zero with hpf
  have pl : (mapL pf wc).length = P.nc := by rw [mapL_eq, List.length_map, wl]
  have hlen : ∀ y ∈ mapL pf wc, y.re.length = 5 ∧ y.im.length = 5 := by
    intro y hy
    rw [mapL_eq, List.mem_map] at hy
    obtain ⟨w, -, rfl⟩ := hy
    exact ⟨rfl, rfl⟩
  have hin : ∀ {z l : ℕ}, z < P.nc → l < P.c → P.c * z + l < P.n := by
    intro z l hz hl
    unfold Par.n
    calc P.c * z + l < P.c * z + P.c := by omega
      _ = P.c * (z + 1) := by ring
      _ ≤ _ := Nat.mul_le_mul_left _ hz
  have rows : ∀ z < P.nc, ∀ q < 5, Row P (((mapL pf wc).getD z (pf 0)).re.getD q 0) (fun l => (powI P.su G.cs G.sn cv sv (W (P.c * z + l)) q).1) ∧
      Row P (((mapL pf wc).getD z (pf 0)).im.getD q 0) (fun l => (powI P.su G.cs G.sn cv sv (W (P.c * z + l)) q).2) := by
    intro z hz q hq
    rw [mapL_eq, E99Hoop.PairCert.Tab.getD_map' pf wc (by rw [wl]; exact hz) (pf 0) 0]
    exact powers_row hP hR (wChunks_row hP f1 g1 hb hz) (fun l hl => w9 _ (hin hz hl)) q hq
  set wv : ℕ → ℕ → Wave := fun p i => (G.groups.getD p []).getD i ⟨0, true⟩ with hwv
  have hq5 : ∀ p < 5, ∀ i < waveNum G.groups p, (wv p i).q < 5 := by
    intro p hp i hi
    have h1 : G.groups.getD p [] ∈ G.groups := by
      rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem (by omega)]; exact List.getElem_mem _
    refine hgq _ h1 _ ?_
    simp only [hwv]
    rw [List.getD_eq_getElem?_getD (l := G.groups.getD p []), List.getElem?_eq_getElem hi]; exact List.getElem_mem _
  let ed : ℕ → ℕ → ℕ → ℤ × ℤ := fun p i j => eD P (wv p i) (powI P.su G.cs G.sn cv sv (W (P.c * ((j / P.c + k) % P.nc) + j % P.c)) p) (powI P.su G.cs G.sn cv sv (W j) (wv p i).q)
  have err : ∀ p < 5, ∀ i < waveNum G.groups p, ∀ j < P.n,
      |((ed p i j).1 : ℝ) - 2 ^ P.se * Real.cos (phase R (2 * π * j / P.n + ang o.f) p (wv p i))| ≤ 1 / 2 + 2 ^ P.se * (2560 / 2 ^ P.su) ∧
      |((ed p i j).2 : ℝ) - 2 ^ P.se * Real.sin (phase R (2 * π * j / P.n + ang o.f) p (wv p i))| ≤ 1 / 2 + 2 ^ P.se * (2560 / 2 ^ P.su) := by
    intro p hp i hi j hj
    have hz : (j / P.c + k) % P.nc < P.nc := Nat.mod_lt _ hnc
    have hl : j % P.c < P.c := Nat.mod_lt _ hc
    set j1 := P.c * ((j / P.c + k) % P.nc) + j % P.c with hj1
    have hj1n : j1 < P.n := hin hz hl
    have es : Real.sin (θ j1) = Real.sin (θ j + 2 * π / 3) := by
      have := sin_third (c := P.c) (k := k) (z := j / P.c) (l := j % P.c) hc k0 φ
      rw [Nat.div_add_mod] at this
      simp only [hθ, hj1, Par.n, hk]
      exact this
    have a1 := pow_true co (w9 _ hj1n) (w3 _ hj1n) hp
    have a2 := pow_true co (w9 _ hj) (w3 _ hj) (hq5 p hp i hi)
    have b1 := wy _ hj1n
    rw [es] at a1 b1
    have small := one_small R0 R1 b1 (wy _ hj)
    have n1 := pwB_nonneg ((W j1 : ℝ) / 2 ^ P.su)
    have u1 := pwB_le ((W j1 : ℝ) / 2 ^ P.su)
    have u2 := pwB_le ((W j : ℝ) / 2 ^ P.su)
    have r := eD_err hP (wv p i) a1 a2 (by linarith) (by linarith) (by linarith) (by linarith)
    have ep : 8 * (p : ℝ) * (zt R * Real.sin (θ j + 2 * π / 3)) + ((wv p i).sg : ℝ) * (8 * ((wv p i).q : ℝ) * (zt R * Real.sin (θ j))) =
        phase R (2 * π * j / P.n + ang o.f) p (wv p i) := by
      unfold phase zt; simp only [hθ, hφ]; ring
    rw [ep] at r
    exact r
  refine ⟨ed, ?_, ?_, ?_⟩
  · have hq : P.con.nc3 ≤ (mapL pf wc).length := by rw [pl, hk3, hk]; omega
    obtain ⟨t1, t2⟩ := eTable_length P.con G.groups (mapL pf wc) hg5 hq
    refine ⟨t1, fun p hp => ⟨(t2 p hp).1, fun i hi => ⟨((t2 p hp).2 i hi).trans pl, fun z hz => ?_⟩⟩⟩
    rw [eTable_getD P.con G.groups (mapL pf wc) hg5 hq hlen hp hi (by rw [pl]; exact hz) (hq5 p hp i hi) (pf 0), pl, hk3]
    have hz1 : (z + k) % P.nc < P.nc := Nat.mod_lt _ hnc
    have r1 := rows _ hz1 p hp
    have r2 := rows z hz _ (hq5 p hp i hi)
    have ch := eChunk_row hP (wv p i) (X := fun l => powI P.su G.cs G.sn cv sv (W (P.c * ((z + k) % P.nc) + l)) p)
      (Y := fun l => powI P.su G.cs G.sn cv sv (W (P.c * z + l)) (wv p i).q) r1.1 r1.2 r2.1 r2.2
      (fun l hl => pow_sml co (w9 _ (hin hz hl)) (hq5 p hp i hi)) (fun l hl => pow_nrm co (w9 _ (hin hz1 hl)) hp) (fun l hl => pow_nrm co (w9 _ (hin hz hl)) (hq5 p hp i hi))
    have ee : ∀ l < P.c, ed p i (P.c * z + l) = eD P (wv p i) (powI P.su G.cs G.sn cv sv (W (P.c * ((z + k) % P.nc) + l)) p)
        (powI P.su G.cs G.sn cv sv (W (P.c * z + l)) (wv p i).q) := by
      intro l hl
      have d1 : (P.c * z + l) / P.c = z := by rw [Nat.mul_add_div hc, Nat.div_eq_of_lt hl, add_zero]
      have d2 : (P.c * z + l) % P.c = l := by rw [Nat.mul_add_mod, Nat.mod_eq_of_lt hl]
      simp only [ed, d1, d2]
    exact ⟨IsPack.congr ch.1 fun l hl => by rw [ee l hl], IsPack.congr ch.2 fun l hl => by rw [ee l hl]⟩
  · intro p hp i hi j hj
    obtain ⟨r1, r2⟩ := err p hp i hi j hj
    have E0 : (0 : ℝ) < 2 ^ P.se := by positivity
    have E8 : (256 : ℝ) ≤ 2 ^ P.se := by
      have := pow_le_pow_right₀ (by norm_num : (1 : ℝ) ≤ 2) hP.se_lo
      linarith
    have q : 2 ^ P.se * (2560 / 2 ^ P.su) ≤ (2 : ℝ) ^ P.se * (1 / 64) := by
      refine mul_le_mul_of_nonneg_left ?_ E0.le
      rw [div_le_iff₀ S0]; linarith
    have fin : ∀ (e : ℤ) (v : ℝ), |v| ≤ 1 → |(e : ℝ) - 2 ^ P.se * v| ≤ 1 / 2 + 2 ^ P.se * (2560 / 2 ^ P.su) → 16 * |e| ≤ 17 * 2 ^ P.se := by
      intro e v hv he
      have h1 := abs_add_le ((e : ℝ) - 2 ^ P.se * v) (2 ^ P.se * v)
      rw [sub_add_cancel, abs_mul, abs_of_pos E0] at h1
      have h2 : 2 ^ P.se * |v| ≤ 2 ^ P.se := mul_le_of_le_one_right E0.le hv
      have h3 : (16 : ℝ) * |(e : ℝ)| ≤ 17 * 2 ^ P.se := by linarith
      exact_mod_cast h3
    exact ⟨fin _ _ (Real.abs_cos_le_one _) r1, fin _ _ (Real.abs_sin_le_one _) r2⟩
  · intro p hp i hi j hj
    obtain ⟨r1, r2⟩ := err p hp i hi j hj
    exact ⟨r1.trans (by linarith), r2.trans (by linarith)⟩
end E99Hoop.PairCert
end

section -- E99Hoop.Cert.TestStage
open Real
namespace E99Hoop.PairCert
def TrigSq (P : Par) (ct sn : ℕ → ℤ) : Prop := ∀ j : ℕ, 15 * (ct j ^ 2 + sn j ^ 2) ≤ 16 * (P.tt : ℤ) ^ 2
theorem trigSq_of_OK {P : Par} (hP : P.Good) {ct sn : ℕ → ℤ} {eT : ℝ} (h : TrigOK P ct sn eT) (he : eT ≤ 1) : TrigSq P ct sn := by
  intro j
  obtain ⟨h1, h2⟩ := h j
  have ht : (1024 : ℝ) ≤ P.tt := by exact_mod_cast hP.tt_lo
  have hcs := Real.cos_sq_add_sin_sq (2 * π * j / 48)
  set C := Real.cos (2 * π * j / 48)
  set S := Real.sin (2 * π * j / 48)
  obtain ⟨a1, a2⟩ := abs_le.1 (h1.trans he)
  obtain ⟨b1, b2⟩ := abs_le.1 (h2.trans he)
  set T : ℝ := (P.tt : ℝ)
  set u := (ct j : ℝ) - T * C
  set v := (sn j : ℝ) - T * S
  have e1 : (ct j : ℝ) = T * C + u := by ring
  have e2 : (sn j : ℝ) = T * S + v := by ring
  have hu : u ^ 2 ≤ 1 := by nlinarith
  have hv : v ^ 2 ≤ 1 := by nlinarith
  have key : (15 : ℝ) * ((ct j : ℝ) ^ 2 + (sn j : ℝ) ^ 2) ≤ 16 * T ^ 2 := by
    have hTT : (T * C) ^ 2 + (T * S) ^ 2 = T ^ 2 := by rw [mul_pow, mul_pow, ← mul_add, hcs, mul_one]
    rw [e1, e2]
    have m1 : (T * C + u) ^ 2 ≤ 31 / 30 * (T * C) ^ 2 + 31 * u ^ 2 := by nlinarith [sq_nonneg (T * C - 30 * u)]
    have m2 : (T * S + v) ^ 2 ≤ 31 / 30 * (T * S) ^ 2 + 31 * v ^ 2 := by nlinarith [sq_nonneg (T * S - 30 * v)]
    nlinarith
  have key' : (15 : ℝ) * ((ct j : ℝ) ^ 2 + (sn j : ℝ) ^ 2) ≤ 16 * (P.tt : ℝ) ^ 2 := key
  exact_mod_cast key'
def TestStageR : Prop :=
  ∀ (P : Par) (groups : List (List Wave)) (tr : Trig) (ct sn : ℕ → ℤ) (xs : List XRow) (c : List (List (List Tr))) (X : ℕ → ℕ → ℕ → ℤ × ℤ) (t : ℕ),
    P.Good → groups.length = 5 → (∀ g ∈ groups, ∀ w ∈ g, w.q < 5) → (∀ g ∈ groups, g.length ≤ 9) → TrigHolds P tr ct sn → TrigBd P ct sn → TrigSq P ct sn → t ≤ 2 * P.k0 →
    XTabHolds P groups c X → XBd P groups X → (∀ xr ∈ xs, ∃ x : ℕ, XHolds P xr ct sn x) →
    (fun Y : List Pr => allL (testX P.con t (Nat.add P.con.topA (Nat.mul t P.con.rA)) (Nat.add P.con.topA (Nat.mul (Nat.mul 6 t) P.con.rA))
        (Nat.mul P.con.tt (sumL (mapL Pr.re Y))) (Nat.mul P.con.tt (sumL (mapL Pr.im Y))) Y) xs) (zipL (groupY P.con tr) groups c) = true →
    ∀ xr ∈ xs, ∀ x : ℕ, XHolds P xr ct sn x → ∀ y < 48, ∀ j < P.n, ∀ σ : ℤ, σ = 1 ∨ σ = -1 →
      Six ((t : ℤ) - P.k0) (Vint groups ct sn X σ x y j) (Vint groups ct sn X σ x y ((j + 1) % P.n)) (Vint groups ct sn X σ x y ((j + 2) % P.n))
        (Vint groups ct sn X σ x y ((j + 3) % P.n))
section
variable {P : Par} {groups : List (List Wave)} {ct sn : ℕ → ℤ} {X : ℕ → ℕ → ℕ → ℤ × ℤ}
theorem sg_abs (w : Wave) : w.sg = 1 ∨ w.sg = -1 := by unfold Wave.sg; split <;> simp
theorem Y_bd (hP : P.Good) (hB : TrigBd P ct sn) (hX : XBd P groups X) {p : ℕ} (hp : p < 5) (y : ℕ) {j : ℕ} (hj : j < P.n) :
    |(Yint groups ct sn X p y j).1| < P.kY ∧ |(Yint groups ct sn X p y j).2| < P.kY := by
  have h1 := hX j hj
  have h2 : ∑ i ∈ Finset.range (waveNum groups p), (|(X p i j).1| + |(X p i j).2|) ≤ 15 * 2 ^ P.sx :=
    le_trans (Finset.single_le_sum (f := fun p => ∑ i ∈ Finset.range (waveNum groups p), (|(X p i j).1| + |(X p i j).2|))
      (fun p _ => Finset.sum_nonneg fun i _ => by positivity) (Finset.mem_range.2 hp)) h1
  have ht : (0 : ℤ) < P.tt := by have := hP.tt_lo; exact_mod_cast (by omega : 0 < P.tt)
  have hk : (P.kY : ℤ) = 16 * 2 ^ P.sx * P.tt := by unfold Par.kY; push_cast; rw [pow_add]; ring
  have h3 : (∑ i ∈ Finset.range (waveNum groups p), (|(X p i j).1| + |(X p i j).2|)) * P.tt < P.kY := by
    rw [hk]
    have : (0 : ℤ) < 2 ^ P.sx := by positivity
    nlinarith
  have term : ∀ (a b c d s : ℤ), (s = 1 ∨ s = -1) → |c| ≤ P.tt → |d| ≤ P.tt → |a * c + s * b * d| ≤ (|a| + |b|) * P.tt := fun a b c d s hs hc hd => by
    have e : |s| = 1 := by rcases hs with rfl | rfl <;> simp
    calc |a * c + s * b * d| ≤ |a * c| + |s * b * d| := abs_add_le _ _
      _ = |a| * |c| + |b| * |d| := by rw [abs_mul, abs_mul, abs_mul, e, one_mul]
      _ ≤ |a| * P.tt + |b| * P.tt := add_le_add (mul_le_mul_of_nonneg_left hc (abs_nonneg _)) (mul_le_mul_of_nonneg_left hd (abs_nonneg _))
      _ = _ := by ring
  unfold Yint
  dsimp only
  constructor
  · refine lt_of_le_of_lt ((Finset.abs_sum_le_sum_abs _ _).trans ?_) h3
    rw [Finset.sum_mul]
    refine Finset.sum_le_sum fun i _ => ?_
    have := term (X p i j).1 (X p i j).2 (ct (((groups.getD p []).getD i ⟨0, true⟩).q * y)) (sn (((groups.getD p []).getD i ⟨0, true⟩).q * y))
      (-((groups.getD p []).getD i ⟨0, true⟩).sg) (by rcases sg_abs ((groups.getD p []).getD i ⟨0, true⟩) with h | h <;> rw [h] <;> simp) (hB _).1 (hB _).2
    rwa [neg_mul, neg_mul, ← sub_eq_add_neg] at this
  · refine lt_of_le_of_lt ((Finset.abs_sum_le_sum_abs _ _).trans ?_) h3
    rw [Finset.sum_mul]
    refine Finset.sum_le_sum fun i _ => ?_
    have := term (X p i j).2 (X p i j).1 (ct (((groups.getD p []).getD i ⟨0, true⟩).q * y)) (sn (((groups.getD p []).getD i ⟨0, true⟩).q * y))
      ((groups.getD p []).getD i ⟨0, true⟩).sg (sg_abs _) (hB _).1 (hB _).2
    rwa [add_comm (|(X p i j).2|)] at this
theorem trig_term {T c s c' s' a e : ℤ} (h : 15 * (c ^ 2 + s ^ 2) ≤ 16 * T ^ 2) (h' : 15 * (c' ^ 2 + s' ^ 2) ≤ 16 * T ^ 2) (he : e = 1 ∨ e = -1) :
    15 * |a * (c * c' + e * (s * s'))| ≤ 16 * T ^ 2 * |a| := by
  have k : 15 * |c * c' + e * (s * s')| ≤ 16 * T ^ 2 := by
    rw [← abs_of_nonneg (show (0 : ℤ) ≤ 15 by norm_num), ← abs_mul]
    rcases he with rfl | rfl <;> refine abs_le.2 ⟨?_, ?_⟩ <;>
      nlinarith [sq_nonneg (c - c'), sq_nonneg (c + c'), sq_nonneg (s - s'), sq_nonneg (s + s')]
  rw [abs_mul]
  nlinarith [mul_le_mul_of_nonneg_left k (abs_nonneg a)]
theorem V_bd (hB : TrigSq P ct sn) (hX : XBd P groups X) {σ : ℤ} (hσ : σ = 1 ∨ σ = -1) (x y : ℕ) {j : ℕ} (hj : j < P.n) :
    |Vint groups ct sn X σ x y j| ≤ P.k0 := by
  have hk : (P.k0 : ℤ) = 16 * 2 ^ P.sx * (P.tt : ℤ) ^ 2 := by unfold Par.k0; push_cast; rw [pow_add]; ring
  have h1 := hX j hj
  have key : 15 * |Vint groups ct sn X σ x y j| ≤
      16 * (P.tt : ℤ) ^ 2 * ∑ p ∈ Finset.range 5, ∑ i ∈ Finset.range (waveNum groups p), (|(X p i j).1| + |(X p i j).2|) := by
    unfold Vint
    refine (mul_le_mul_of_nonneg_left (Finset.abs_sum_le_sum_abs _ _) (by norm_num)).trans ?_
    rw [Finset.mul_sum, Finset.mul_sum]
    refine Finset.sum_le_sum fun p _ => ?_
    unfold Yint
    dsimp only
    rw [Finset.sum_mul, Finset.mul_sum, Finset.sum_mul, ← Finset.sum_sub_distrib]
    refine (mul_le_mul_of_nonneg_left (Finset.abs_sum_le_sum_abs _ _) (by norm_num)).trans ?_
    rw [Finset.mul_sum, Finset.mul_sum]
    refine Finset.sum_le_sum fun i _ => ?_
    set w := (groups.getD p []).getD i ⟨0, true⟩
    set a := (X p i j).1
    set b := (X p i j).2
    have e1 : -(σ * w.sg) = 1 ∨ -(σ * w.sg) = -1 := by rcases hσ with h | h <;> rcases sg_abs w with h' | h' <;> rw [h, h'] <;> simp
    have t1 := trig_term (a := a) (hB (w.q * y)) (hB (p * x)) e1
    have e2 : σ * w.sg = 1 ∨ σ * w.sg = -1 := by rcases hσ with h | h <;> rcases sg_abs w with h' | h' <;> rw [h, h'] <;> simp
    have t2 := trig_term (T := P.tt) (c := ct (w.q * y)) (s := sn (w.q * y)) (c' := sn (p * x)) (s' := ct (p * x)) (a := b) (hB (w.q * y))
      (by have := hB (p * x); linarith) e2
    have sq : σ * σ = 1 := by rcases hσ with h | h <;> rw [h] <;> norm_num
    have e3 : (a * ct (w.q * y) - w.sg * b * sn (w.q * y)) * ct (p * x) - σ * (b * ct (w.q * y) + w.sg * a * sn (w.q * y)) * sn (p * x) =
        a * (ct (w.q * y) * ct (p * x) + -(σ * w.sg) * (sn (w.q * y) * sn (p * x))) +
          -(σ * (b * (ct (w.q * y) * sn (p * x) + σ * w.sg * (sn (w.q * y) * ct (p * x))))) := by
      linear_combination (w.sg * b * sn (w.q * y) * ct (p * x)) * sq
    have aσ : |σ| = 1 := by rcases hσ with h | h <;> rw [h] <;> simp
    have t3 := abs_add_le (a * (ct (w.q * y) * ct (p * x) + -(σ * w.sg) * (sn (w.q * y) * sn (p * x))))
      (-(σ * (b * (ct (w.q * y) * sn (p * x) + σ * w.sg * (sn (w.q * y) * ct (p * x))))))
    rw [abs_neg, abs_mul σ, aσ, one_mul] at t3
    rw [e3]
    linarith
  rw [hk]
  have : 0 ≤ 16 * (P.tt : ℤ) ^ 2 := by positivity
  nlinarith [mul_le_mul_of_nonneg_left h1 this]
end
def wMinus (P : Par) (C S ka kb Wr Wi : ℕ) : ℕ :=
  (C + S + (P.con.k0 + 10 * (P.con.kY * P.con.tt) - (ka + kb)) * P.con.rA) - (Wr + Wi + (ka + kb - (P.con.k0 + 10 * (P.con.kY * P.con.tt))) * P.con.rA)
def wPlus (P : Par) (C S ka kb Wr Wi : ℕ) : ℕ := (C + Wi + (P.con.k0 + kb - ka) * P.con.rA) - (S + Wr + (ka - (P.con.k0 + kb)) * P.con.rA)
theorem testX_eq (P : Par) (t t1 t6 Wr Wi : ℕ) (Y : List Pr) (x : XRow) : testX P.con t t1 t6 Wr Wi Y x =
    @Bool.rec (fun _ => Bool) false
      (test P.con t t1 t6 (wMinus P (sumL (zipL (fun (a : ℕ) (y : Pr) => a * y.re) x.a Y)) (sumL (zipL (fun (b : ℕ) (y : Pr) => b * y.im) x.b Y))
        (P.con.kY * sumL x.a) (P.con.kY * sumL x.b) Wr Wi))
      (test P.con t t1 t6 (wPlus P (sumL (zipL (fun (a : ℕ) (y : Pr) => a * y.re) x.a Y)) (sumL (zipL (fun (b : ℕ) (y : Pr) => b * y.im) x.b Y))
        (P.con.kY * sumL x.a) (P.con.kY * sumL x.b) Wr Wi)) := rfl
theorem rec_and {a b : Bool} (h : @Bool.rec (fun _ => Bool) false b a = true) : a = true ∧ b = true := by
  cases a <;> simp_all
theorem w_pack {P : Par} (hP : P.Good) {N : ℕ} (hN : N = 48 * (P.n + 3)) {C S ka kb Wr Wi : ℕ} (y1 y2 : ℕ → ℕ → ℤ) (al be : ℕ → ℤ)
    (hC : IsPack P.F N C (fun D => ∑ p ∈ Finset.range 5, (P.tt + al p) * (y1 p D + P.kY)))
    (hS : IsPack P.F N S (fun D => ∑ p ∈ Finset.range 5, (P.tt + be p) * (y2 p D + P.kY)))
    (hr : IsPack P.F N Wr (fun D => P.tt * ∑ p ∈ Finset.range 5, (y1 p D + P.kY)))
    (hi : IsPack P.F N Wi (fun D => P.tt * ∑ p ∈ Finset.range 5, (y2 p D + P.kY)))
    (ha : (ka : ℤ) = P.kY * ∑ p ∈ Finset.range 5, (P.tt + al p)) (hb : (kb : ℤ) = P.kY * ∑ p ∈ Finset.range 5, (P.tt + be p)) :
    ((∀ D < N, 0 ≤ ∑ p ∈ Finset.range 5, (y1 p D * al p - 1 * y2 p D * be p) + P.k0) →
      IsPack P.F N (wPlus P C S ka kb Wr Wi) (fun D => ∑ p ∈ Finset.range 5, (y1 p D * al p - 1 * y2 p D * be p) + P.k0)) ∧
    ((∀ D < N, 0 ≤ ∑ p ∈ Finset.range 5, (y1 p D * al p - -1 * y2 p D * be p) + P.k0) →
      IsPack P.F N (wMinus P C S ka kb Wr Wi) (fun D => ∑ p ∈ Finset.range 5, (y1 p D * al p - -1 * y2 p D * be p) + P.k0)) := by
  have hF := hP.F_pos
  unfold wPlus wMinus
  rw [P.con_rA, P.con_k0, P.con_kY, P.con_tt, ← hN]
  simp only [Finset.sum_range_succ, Finset.sum_range_zero, zero_add] at hC hS hr hi ha hb ⊢
  constructor
  · intro h0
    obtain ⟨d, hd⟩ : ∃ d, P.k0 + kb - ka = d := ⟨_, rfl⟩
    obtain ⟨e, he⟩ : ∃ e, ka - (P.k0 + kb) = e := ⟨_, rfl⟩
    have hde : (d : ℤ) - e = P.k0 + kb - ka := by omega
    rw [ha, hb] at hde
    rw [hd, he]
    have q := ((hC.add hi).add (const_pack hF N d)).sub ((hS.add hr).add (const_pack hF N e)) fun D hD => by
      have := h0 D hD
      linear_combination this - hde
    exact q.congr fun D _ => by linear_combination hde
  · intro h0
    obtain ⟨d, hd⟩ : ∃ d, P.k0 + 10 * (P.kY * P.tt) - (ka + kb) = d := ⟨_, rfl⟩
    obtain ⟨e, he⟩ : ∃ e, ka + kb - (P.k0 + 10 * (P.kY * P.tt)) = e := ⟨_, rfl⟩
    have hde : (d : ℤ) - e = P.k0 + 10 * (P.kY * P.tt) - (ka + kb) := by
      obtain ⟨m, hm⟩ : ∃ m, P.kY * P.tt = m := ⟨_, rfl⟩
      rw [hm] at hd he
      have : (P.kY : ℤ) * P.tt = m := by exact_mod_cast hm
      rw [this]
      omega
    rw [ha, hb] at hde
    rw [hd, he]
    have q := ((hC.add hS).add (const_pack hF N d)).sub ((hr.add hi).add (const_pack hF N e)) fun D hD => by
      have := h0 D hD
      linear_combination this - hde
    exact q.congr fun D _ => by linear_combination hde
theorem testStageR : TestStageR := by
  intro P groups tr ct sn xs c X t hP hg hq _ hT hB hB2 ht hX hXB _ h xr hxr x hx y hy j hj σ hσ
  have hn := hP.n_pos
  obtain ⟨la, lb, hx⟩ := hx
  have hcl := hX.1
  set Y := zipL (groupY P.con tr) groups c with hYdef
  have eY : Y = List.zipWith (groupY P.con tr) groups c := zipL_eq _ _ _
  have lY : Y.length = 5 := by rw [eY]; simp [hg, hcl]
  have h' : allL (testX P.con t (P.con.topA + t * P.con.rA) (P.con.topA + 6 * t * P.con.rA) (P.con.tt * sumL (mapL Pr.re Y)) (P.con.tt * sumL (mapL Pr.im Y)) Y) xs = true := h
  rw [allL_eq, List.all_eq_true] at h'
  have h2 := h' xr hxr
  rw [testX_eq] at h2
  obtain ⟨tp, tm⟩ := rec_and h2
  have py : ∀ p < 5, IsPack P.F (48 * (P.n + 3)) (Y.getD p ⟨0, 0⟩).re (fun D => (Yint groups ct sn X p (D % 48) (D / 48 % P.n)).1 + P.kY) ∧
      IsPack P.F (48 * (P.n + 3)) (Y.getD p ⟨0, 0⟩).im (fun D => (Yint groups ct sn X p (D % 48) (D / 48 % P.n)).2 + P.kY) := fun p hp => by
    rw [eY, getD_zipWith' _ _ _ p [] [] _ (by omega) (by omega)]
    exact groupY_pack hP hT hX hq hg hp fun y _ j hj => Y_bd hP hB hXB hp y hj
  have hC : IsPack P.F (48 * (P.n + 3)) (sumL (zipL (fun (a : ℕ) (y : Pr) => a * y.re) xr.a Y))
      (fun D => ∑ p ∈ Finset.range 5, (P.tt + ct (p * x)) * ((Yint groups ct sn X p (D % 48) (D / 48 % P.n)).1 + P.kY)) := by
    refine sum_pack (x := fun p => xr.a.getD p 0 * (Y.getD p ⟨0, 0⟩).re) ?_ fun p hp => ?_
    · rw [sumL_eq, zipL_eq, sum_cast, List.length_zipWith, la, lY, Nat.min_self]
      exact Finset.sum_congr rfl fun p hp => by
        have := Finset.mem_range.1 hp
        rw [getD_zipWith' _ _ _ p 0 ⟨0, 0⟩ _ (by omega) (by omega)]
    · have := (py p hp).1.smul (xr.a.getD p 0)
      rwa [(hx p hp).1] at this
  have hS : IsPack P.F (48 * (P.n + 3)) (sumL (zipL (fun (b : ℕ) (y : Pr) => b * y.im) xr.b Y))
      (fun D => ∑ p ∈ Finset.range 5, (P.tt + sn (p * x)) * ((Yint groups ct sn X p (D % 48) (D / 48 % P.n)).2 + P.kY)) := by
    refine sum_pack (x := fun p => xr.b.getD p 0 * (Y.getD p ⟨0, 0⟩).im) ?_ fun p hp => ?_
    · rw [sumL_eq, zipL_eq, sum_cast, List.length_zipWith, lb, lY, Nat.min_self]
      exact Finset.sum_congr rfl fun p hp => by
        have := Finset.mem_range.1 hp
        rw [getD_zipWith' _ _ _ p 0 ⟨0, 0⟩ _ (by omega) (by omega)]
    · have := (py p hp).2.smul (xr.b.getD p 0)
      rwa [(hx p hp).2] at this
  have hWr : IsPack P.F (48 * (P.n + 3)) (P.con.tt * sumL (mapL Pr.re Y))
      (fun D => P.tt * ∑ p ∈ Finset.range 5, ((Yint groups ct sn X p (D % 48) (D / 48 % P.n)).1 + P.kY)) := by
    refine (sum_pack (x := fun p => (Y.getD p ⟨0, 0⟩).re) ?_ fun p hp => (py p hp).1).smul P.tt
    rw [sumL_eq, mapL_eq, sum_cast, List.length_map, lY]
    exact Finset.sum_congr rfl fun p hp => by rw [getD_map' _ _ p ⟨0, 0⟩ _ (by have := Finset.mem_range.1 hp; omega)]
  have hWi : IsPack P.F (48 * (P.n + 3)) (P.con.tt * sumL (mapL Pr.im Y))
      (fun D => P.tt * ∑ p ∈ Finset.range 5, ((Yint groups ct sn X p (D % 48) (D / 48 % P.n)).2 + P.kY)) := by
    refine (sum_pack (x := fun p => (Y.getD p ⟨0, 0⟩).im) ?_ fun p hp => (py p hp).2).smul P.tt
    rw [sumL_eq, mapL_eq, sum_cast, List.length_map, lY]
    exact Finset.sum_congr rfl fun p hp => by rw [getD_map' _ _ p ⟨0, 0⟩ _ (by have := Finset.mem_range.1 hp; omega)]
  have ha : ((P.con.kY * sumL xr.a : ℕ) : ℤ) = P.kY * ∑ p ∈ Finset.range 5, (P.tt + ct (p * x)) := by
    rw [Nat.cast_mul, sumL_eq, sum_cast, la, P.con_kY]
    congr 1
    exact Finset.sum_congr rfl fun p hp => (hx p (Finset.mem_range.1 hp)).1
  have hb : ((P.con.kY * sumL xr.b : ℕ) : ℤ) = P.kY * ∑ p ∈ Finset.range 5, (P.tt + sn (p * x)) := by
    rw [Nat.cast_mul, sumL_eq, sum_cast, lb, P.con_kY]
    congr 1
    exact Finset.sum_congr rfl fun p hp => (hx p (Finset.mem_range.1 hp)).2
  obtain ⟨wp, wm⟩ := w_pack hP rfl (fun p D => (Yint groups ct sn X p (D % 48) (D / 48 % P.n)).1) (fun p D => (Yint groups ct sn X p (D % 48) (D / 48 % P.n)).2)
    (fun p => ct (p * x)) (fun p => sn (p * x)) hC hS hWr hWi ha hb
  have nn : ∀ σ : ℤ, σ = 1 ∨ σ = -1 → ∀ D : ℕ, 0 ≤ Vint groups ct sn X σ x (D % 48) (D / 48 % P.n) + P.k0 := fun σ hσ D => by
    have := (abs_le.1 (V_bd (P := P) hB2 hXB hσ x (D % 48) (Nat.mod_lt (D / 48) hn))).1
    linarith
  rcases hσ with rfl | rfl
  · exact test_six hP (Vint groups ct sn X 1 x) (wp fun D _ => nn 1 (Or.inl rfl) D) (fun y _ j hj => V_bd hB2 hXB (Or.inl rfl) x y hj) ht tp y hy j hj
  · exact test_six hP (Vint groups ct sn X (-1) x) (wm fun D _ => nn (-1) (Or.inr rfl) D) (fun y _ j hj => V_bd hB2 hXB (Or.inr rfl) x y hj) ht tm y hy j hj
end E99Hoop.PairCert
end

section -- E99Hoop.Cert.XBound
namespace E99Hoop.PairCert
def nv (P : Par) (td : Dig) (p i j : ℕ) (nd : Node) : ℤ := |(td nd.r p i ((j + nd.s / P.F) % P.n)).1| + |(td nd.r p i ((j + nd.s / P.F) % P.n)).2|
def asum (P : Par) (td : Dig) (l : List Node) (p i j : ℕ) : ℤ := (l.map fun nd : Node => (nd.w : ℤ) * nv P td p i j nd).sum
theorem nv_nonneg (P : Par) (td : Dig) (p i j : ℕ) (nd : Node) : 0 ≤ nv P td p i j nd := by unfold nv; positivity
theorem asum_cons (P : Par) (td : Dig) (nd : Node) (l : List Node) (p i j : ℕ) : asum P td (nd :: l) p i j = nd.w * nv P td p i j nd + asum P td l p i j := by
  simp [asum]
theorem asum_nonneg (P : Par) (td : Dig) (l : List Node) (p i j : ℕ) : 0 ≤ asum P td l p i j := by
  induction l with
  | nil => simp [asum]
  | cons nd l ih => rw [asum_cons]; exact add_nonneg (mul_nonneg (by positivity) (nv_nonneg _ _ _ _ _ _)) ih
theorem ndSum_abs (P : Par) (td : Dig) (l : List Node) (p i j : ℕ) :
    |ndSum P (fun r j => (td r p i j).1) l j| + |ndSum P (fun r j => (td r p i j).2) l j| ≤ asum P td l p i j := by
  induction l with
  | nil => simp [ndSum, asum]
  | cons nd l ih =>
    have e : ∀ f : ℕ → ℕ → ℤ, ndSum P f (nd :: l) j = nd.w * f nd.r ((j + nd.s / P.F) % P.n) + ndSum P f l j := fun f => by simp [ndSum]
    have hw : (0 : ℤ) ≤ nd.w := by positivity
    rw [e, e, asum_cons]
    have a1 := abs_add_le ((nd.w : ℤ) * (td nd.r p i ((j + nd.s / P.F) % P.n)).1) (ndSum P (fun r j => (td r p i j).1) l j)
    have a2 := abs_add_le ((nd.w : ℤ) * (td nd.r p i ((j + nd.s / P.F) % P.n)).2) (ndSum P (fun r j => (td r p i j).2) l j)
    rw [abs_mul, abs_of_nonneg hw] at a1 a2
    unfold nv
    rw [mul_add]
    linarith
theorem asum_total {P : Par} (h : P.Good) {groups : List (List Wave)} {td : Dig} (hB : CircBd P groups td) (j : ℕ) (l : List Node) (hl : ∀ nd ∈ l, NodeOK P nd) :
    2 * ∑ p ∈ Finset.range 5, ∑ i ∈ Finset.range (waveNum groups p), asum P td l p i j ≤ ((l.map Node.w).sum : ℕ) * 2 ^ P.sm := by
  induction l with
  | nil => simp [asum]
  | cons nd l ih =>
    have i1 := ih fun x hx => hl x (List.mem_cons_of_mem _ hx)
    have hw : (0 : ℤ) ≤ nd.w := by positivity
    have b : 2 * ∑ p ∈ Finset.range 5, ∑ i ∈ Finset.range (waveNum groups p), nv P td p i j nd ≤ 2 ^ P.sm :=
      hB nd.r (hl nd List.mem_cons_self).1 ((j + nd.s / P.F) % P.n) (Nat.mod_lt _ h.n_pos)
    have b' := mul_le_mul_of_nonneg_left b hw
    simp only [asum_cons, Finset.sum_add_distrib, ← Finset.mul_sum]
    rw [List.map_cons, List.sum_cons]
    push_cast at i1 ⊢
    linarith
theorem round_abs (v S : ℤ) (hS : 0 < S) : |(v + S) / (2 * S)| * (2 * S) ≤ |v| + S := by
  have h1 : (v + S) / (2 * S) * (2 * S) ≤ v + S := Int.ediv_mul_le _ (by omega)
  have h2 : v + S < ((v + S) / (2 * S) + 1) * (2 * S) := Int.lt_ediv_add_one_mul_self _ (by omega)
  have h3 := le_abs_self v
  have h4 := neg_abs_le v
  rcases abs_cases ((v + S) / (2 * S)) with ⟨e, _⟩ | ⟨e, _⟩ <;> rw [e] <;> linarith
theorem pow_pred {k : ℕ} (hk : 0 < k) : (2 : ℤ) ^ k = 2 * 2 ^ (k - 1) := by
  obtain ⟨m, rfl⟩ : ∃ m : ℕ, k = m + 1 := ⟨k - 1, by omega⟩
  rw [Nat.add_sub_cancel, pow_succ]; ring
theorem gint_abs {P : Par} (h : P.Good) (td : Dig) (C : Corner) (p i j : ℕ) :
    (|(Gint P td C p i j).1| + |(Gint P td C p i j).2|) * 2 ^ P.sw ≤ asum P td C.pos p i j + asum P td C.neg p i j + 2 ^ P.sw := by
  have hs : (0 : ℤ) < 2 ^ (P.sw - 1) := by positivity
  have e := pow_pred (k := P.sw) (by have := h.sw_lo; omega)
  have a1 := round_abs (ndSum P (fun r j => (td r p i j).1) C.pos j - ndSum P (fun r j => (td r p i j).1) C.neg j) _ hs
  have a2 := round_abs (ndSum P (fun r j => (td r p i j).2) C.pos j - ndSum P (fun r j => (td r p i j).2) C.neg j) _ hs
  have b1 := abs_sub (ndSum P (fun r j => (td r p i j).1) C.pos j) (ndSum P (fun r j => (td r p i j).1) C.neg j)
  have b2 := abs_sub (ndSum P (fun r j => (td r p i j).2) C.pos j) (ndSum P (fun r j => (td r p i j).2) C.neg j)
  have c1 := ndSum_abs P td C.pos p i j
  have c2 := ndSum_abs P td C.neg p i j
  unfold Gint
  dsimp only
  rw [add_mul, e]
  linarith
theorem asum_corner {P : Par} (h : P.Good) {groups : List (List Wave)} {td : Dig} (hB : CircBd P groups td) {C : Corner} (hC : CornerFine P C) (j : ℕ) :
    8 * ∑ p ∈ Finset.range 5, ∑ i ∈ Finset.range (waveNum groups p), (asum P td C.pos p i j + asum P td C.neg p i j) ≤ 21 * 2 ^ P.sm * 2 ^ P.sw := by
  have t1 := asum_total h hB j C.pos hC.pos
  have t2 := asum_total h hB j C.neg hC.neg
  rw [← hC.bal] at t2
  have hw : (8 : ℤ) * ((C.pos.map Node.w).sum : ℕ) ≤ 21 * 2 ^ P.sw := by exact_mod_cast hC.wt8
  have hM : (0 : ℤ) ≤ 2 ^ P.sm := by positivity
  have hw' := mul_le_mul_of_nonneg_right hw hM
  simp only [Finset.sum_add_distrib]
  linarith
theorem gint_one {P : Par} (h : P.Good) {groups : List (List Wave)} {td : Dig} (hB : CircBd P groups td) {C : Corner} (hC : CornerFine P C) {p i : ℕ} (hp : p < 5)
    (hi : i < waveNum groups p) (j : ℕ) : |(Gint P td C p i j).1| + |(Gint P td C p i j).2| ≤ 3 * 2 ^ P.sm := by
  have t := asum_corner h hB hC j
  have n0 : ∀ p i : ℕ, 0 ≤ asum P td C.pos p i j + asum P td C.neg p i j := fun p i => add_nonneg (asum_nonneg _ _ _ _ _ _) (asum_nonneg _ _ _ _ _ _)
  have s1 : asum P td C.pos p i j + asum P td C.neg p i j ≤ ∑ i ∈ Finset.range (waveNum groups p), (asum P td C.pos p i j + asum P td C.neg p i j) :=
    Finset.single_le_sum (f := fun i => asum P td C.pos p i j + asum P td C.neg p i j) (fun _ _ => n0 _ _) (Finset.mem_range.mpr hi)
  have s2 := Finset.single_le_sum (f := fun p => ∑ i ∈ Finset.range (waveNum groups p), (asum P td C.pos p i j + asum P td C.neg p i j))
    (fun _ _ => Finset.sum_nonneg fun _ _ => n0 _ _) (Finset.mem_range.mpr hp)
  have a := gint_abs h td C p i j
  have hS : (0 : ℤ) < 2 ^ P.sw := by positivity
  have hM8 : (8 : ℤ) ≤ 2 ^ P.sm := by
    calc (8 : ℤ) = 2 ^ 3 := by norm_num
      _ ≤ 2 ^ P.sm := pow_le_pow_right₀ (by norm_num) (by have := h.sm_lo; omega)
  have hMS := mul_le_mul_of_nonneg_right hM8 hS.le
  refine le_of_mul_le_mul_right ?_ hS
  linarith
theorem gint_all {P : Par} (h : P.Good) {groups : List (List Wave)} {td : Dig} (hB : CircBd P groups td) (h9 : ∀ p < 5, waveNum groups p ≤ 9) {C : Corner}
    (hC : CornerFine P C) (j : ℕ) :
    8 * ∑ p ∈ Finset.range 5, ∑ i ∈ Finset.range (waveNum groups p), (|(Gint P td C p i j).1| + |(Gint P td C p i j).2|) ≤ 21 * 2 ^ P.sm + 360 := by
  have t := asum_corner h hB hC j
  have hS : (0 : ℤ) < 2 ^ P.sw := by positivity
  refine le_of_mul_le_mul_right ?_ hS
  have k1 : (∑ p ∈ Finset.range 5, ∑ i ∈ Finset.range (waveNum groups p), (|(Gint P td C p i j).1| + |(Gint P td C p i j).2|)) * 2 ^ P.sw ≤
      ∑ p ∈ Finset.range 5, (∑ i ∈ Finset.range (waveNum groups p), (asum P td C.pos p i j + asum P td C.neg p i j) + 9 * 2 ^ P.sw) := by
    rw [Finset.sum_mul]
    refine Finset.sum_le_sum fun p hp => ?_
    rw [Finset.sum_mul]
    have k2 : ∑ i ∈ Finset.range (waveNum groups p), (|(Gint P td C p i j).1| + |(Gint P td C p i j).2|) * 2 ^ P.sw ≤
        ∑ i ∈ Finset.range (waveNum groups p), ((asum P td C.pos p i j + asum P td C.neg p i j) + 2 ^ P.sw) := Finset.sum_le_sum fun i _ => gint_abs h td C p i j
    refine k2.trans ?_
    rw [Finset.sum_add_distrib, Finset.sum_const, Finset.card_range, nsmul_eq_mul]
    have : ((waveNum groups p : ℕ) : ℤ) ≤ 9 := by exact_mod_cast h9 p (Finset.mem_range.mp hp)
    have := mul_le_mul_of_nonneg_right this hS.le
    linarith
  rw [Finset.sum_add_distrib, Finset.sum_const, Finset.card_range, nsmul_eq_mul] at k1
  push_cast at k1
  linarith
theorem prod_abs {g1 g2 e1 e2 V : ℤ} (h1 : 16 * |e1| ≤ V) (h2 : 16 * |e2| ≤ V) :
    16 * |g1 * e1 - g2 * e2| ≤ (|g1| + |g2|) * V ∧ 16 * |g1 * e2 + g2 * e1| ≤ (|g1| + |g2|) * V := by
  have a := abs_sub (g1 * e1) (g2 * e2)
  have b := abs_add_le (g1 * e2) (g2 * e1)
  rw [abs_mul, abs_mul] at a b
  have p1 := mul_le_mul_of_nonneg_left h1 (abs_nonneg g1)
  have p2 := mul_le_mul_of_nonneg_left h2 (abs_nonneg g2)
  have p3 := mul_le_mul_of_nonneg_left h2 (abs_nonneg g1)
  have p4 := mul_le_mul_of_nonneg_left h1 (abs_nonneg g2)
  constructor <;> linarith
theorem Par.Good.sX_add {P : Par} (h : P.Good) : P.sX + P.sx = P.sm + P.se + 1 := by have := h.sx_hi; unfold Par.sX; omega
theorem Par.Good.sX_lo {P : Par} (h : P.Good) : 3 ≤ P.sX := by have := h.sx_hi; have := h.sX_add; omega
theorem xBd_of {P : Par} (h : P.Good) {groups : List (List Wave)} {td ed : Dig} (hB : CircBd P groups td) (h9 : ∀ p < 5, waveNum groups p ≤ 9) (C0 C1 C2 : Corner)
    (hC : ∀ C ∈ [C0, C1, C2], CornerFine P C ∧ EBd P groups (ed C.e)) : XBd P groups (Xint P td ed [C0, C1, C2]) := by
  intro j _
  obtain ⟨c0, e0⟩ := hC C0 (by simp)
  obtain ⟨c1, e1⟩ := hC C1 (by simp)
  obtain ⟨c2, e2⟩ := hC C2 (by simp)
  have g0 := gint_all h hB h9 c0 j
  have g1 := gint_all h hB h9 c1 j
  have g2 := gint_all h hB h9 c2 j
  have hn := h.n_pos
  have hX : (0 : ℤ) < 2 ^ P.sX := by positivity
  have hE : (0 : ℤ) < 2 ^ P.se := by positivity
  have hM : (0 : ℤ) < 2 ^ P.sm := by positivity
  have hx : (0 : ℤ) < 2 ^ P.sx := by positivity
  have eX : (2 : ℤ) ^ P.sX * 2 ^ P.sx = 2 * (2 ^ P.sm * 2 ^ P.se) := by rw [← pow_add, h.sX_add, pow_succ, pow_add]; ring
  have hM20 : (1048576 : ℤ) ≤ 2 ^ P.sm := by
    calc (1048576 : ℤ) = 2 ^ 20 := by norm_num
      _ ≤ 2 ^ P.sm := pow_le_pow_right₀ (by norm_num) h.sm_lo
  have hx16 : (65536 : ℤ) ≤ 2 ^ P.sx := by
    calc (65536 : ℤ) = 2 ^ 16 := by norm_num
      _ ≤ 2 ^ P.sx := pow_le_pow_right₀ (by norm_num) h.sx_lo
  have q1 := mul_le_mul_of_nonneg_right hM20 hE.le
  have q2 := mul_le_mul_of_nonneg_left hx16 hX.le
  have one : ∀ p < 5, ∀ i < waveNum groups p, (|(Xint P td ed [C0, C1, C2] p i j).1| + |(Xint P td ed [C0, C1, C2] p i j).2|) * (16 * 2 ^ P.sX) ≤
      ((|(Gint P td C0 p i j).1| + |(Gint P td C0 p i j).2|) + (|(Gint P td C1 p i j).1| + |(Gint P td C1 p i j).2|) +
        (|(Gint P td C2 p i j).1| + |(Gint P td C2 p i j).2|)) * (34 * 2 ^ P.se) + 16 * 2 ^ P.sX := by
    intro p hp i hi
    have m0 := e0 p hp i hi ((j + C0.rot) % P.n) (Nat.mod_lt _ hn)
    have m1 := e1 p hp i hi ((j + C1.rot) % P.n) (Nat.mod_lt _ hn)
    have m2 := e2 p hp i hi ((j + C2.rot) % P.n) (Nat.mod_lt _ hn)
    have r0 := prod_abs (g1 := (Gint P td C0 p i j).1) (g2 := (Gint P td C0 p i j).2) m0.1 m0.2
    have r1 := prod_abs (g1 := (Gint P td C1 p i j).1) (g2 := (Gint P td C1 p i j).2) m1.1 m1.2
    have r2 := prod_abs (g1 := (Gint P td C2 p i j).1) (g2 := (Gint P td C2 p i j).2) m2.1 m2.2
    have hs : (0 : ℤ) < 2 ^ (P.sX - 1) := by positivity
    have e := pow_pred (k := P.sX) (by have := h.sX_lo; omega)
    unfold Xint
    simp only [List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, add_zero]
    generalize (Gint P td C0 p i j).1 = a0 at *
    generalize (Gint P td C0 p i j).2 = b0 at *
    generalize (Gint P td C1 p i j).1 = a1 at *
    generalize (Gint P td C1 p i j).2 = b1 at *
    generalize (Gint P td C2 p i j).1 = a2 at *
    generalize (Gint P td C2 p i j).2 = b2 at *
    generalize (ed C0.e p i ((j + C0.rot) % P.n)).1 = x0 at *
    generalize (ed C0.e p i ((j + C0.rot) % P.n)).2 = y0 at *
    generalize (ed C1.e p i ((j + C1.rot) % P.n)).1 = x1 at *
    generalize (ed C1.e p i ((j + C1.rot) % P.n)).2 = y1 at *
    generalize (ed C2.e p i ((j + C2.rot) % P.n)).1 = x2 at *
    generalize (ed C2.e p i ((j + C2.rot) % P.n)).2 = y2 at *
    have u1 := round_abs (a0 * x0 - b0 * y0 + (a1 * x1 - b1 * y1 + (a2 * x2 - b2 * y2))) _ hs
    have u2 := round_abs (a0 * y0 + b0 * x0 + (a1 * y1 + b1 * x1 + (a2 * y2 + b2 * x2))) _ hs
    have v1 := abs_add_le (a0 * x0 - b0 * y0) (a1 * x1 - b1 * y1 + (a2 * x2 - b2 * y2))
    have v2 := abs_add_le (a1 * x1 - b1 * y1) (a2 * x2 - b2 * y2)
    have v3 := abs_add_le (a0 * y0 + b0 * x0) (a1 * y1 + b1 * x1 + (a2 * y2 + b2 * x2))
    have v4 := abs_add_le (a1 * y1 + b1 * x1) (a2 * y2 + b2 * x2)
    rw [e]
    linarith [r0.1, r0.2, r1.1, r1.2, r2.1, r2.2]
  have tot : (∑ p ∈ Finset.range 5, ∑ i ∈ Finset.range (waveNum groups p), (|(Xint P td ed [C0, C1, C2] p i j).1| + |(Xint P td ed [C0, C1, C2] p i j).2|)) * (16 * 2 ^ P.sX) ≤
      (∑ p ∈ Finset.range 5, ∑ i ∈ Finset.range (waveNum groups p), (|(Gint P td C0 p i j).1| + |(Gint P td C0 p i j).2|) +
        ∑ p ∈ Finset.range 5, ∑ i ∈ Finset.range (waveNum groups p), (|(Gint P td C1 p i j).1| + |(Gint P td C1 p i j).2|) +
          ∑ p ∈ Finset.range 5, ∑ i ∈ Finset.range (waveNum groups p), (|(Gint P td C2 p i j).1| + |(Gint P td C2 p i j).2|)) * (34 * 2 ^ P.se) + 5 * (9 * (16 * 2 ^ P.sX)) := by
    have k1 : ∀ p ∈ Finset.range 5, (∑ i ∈ Finset.range (waveNum groups p), (|(Xint P td ed [C0, C1, C2] p i j).1| + |(Xint P td ed [C0, C1, C2] p i j).2|)) * (16 * 2 ^ P.sX) ≤
        (∑ i ∈ Finset.range (waveNum groups p), ((|(Gint P td C0 p i j).1| + |(Gint P td C0 p i j).2|) + (|(Gint P td C1 p i j).1| + |(Gint P td C1 p i j).2|) +
          (|(Gint P td C2 p i j).1| + |(Gint P td C2 p i j).2|))) * (34 * 2 ^ P.se) + 9 * (16 * 2 ^ P.sX) := by
      intro p hp
      rw [Finset.sum_mul]
      refine (Finset.sum_le_sum fun i hi => one p (Finset.mem_range.mp hp) i (Finset.mem_range.mp hi)).trans ?_
      rw [Finset.sum_add_distrib, ← Finset.sum_mul, Finset.sum_const, Finset.card_range, nsmul_eq_mul]
      have : ((waveNum groups p : ℕ) : ℤ) ≤ 9 := by exact_mod_cast h9 p (Finset.mem_range.mp hp)
      have := mul_le_mul_of_nonneg_right this (show (0 : ℤ) ≤ 16 * 2 ^ P.sX by positivity)
      linarith
    rw [Finset.sum_mul]
    refine (Finset.sum_le_sum k1).trans ?_
    rw [Finset.sum_add_distrib, ← Finset.sum_mul, Finset.sum_const, Finset.card_range, nsmul_eq_mul]
    simp only [Finset.sum_add_distrib]
    exact le_of_eq (by push_cast; ring)
  refine le_of_mul_le_mul_right (tot.trans ?_) (show (0 : ℤ) < 16 * 2 ^ P.sX by positivity)
  have g3 := mul_le_mul_of_nonneg_right (add_le_add (add_le_add g0 g1) g2) hE.le
  have eX' : 15 * (2 : ℤ) ^ P.sx * (16 * 2 ^ P.sX) = 480 * (2 ^ P.sm * 2 ^ P.se) := by linarith
  rw [eX']
  linarith
end E99Hoop.PairCert
end
