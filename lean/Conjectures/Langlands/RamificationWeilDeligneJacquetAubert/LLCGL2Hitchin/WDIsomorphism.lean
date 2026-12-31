
import Conjectures.Langlands.RamificationWeilDeligneJacquetAubert.LLCGL2Hitchin.WDDeterminant



/-! Isomorphism classification of the three normal forms. The order of a
diagonal pair is immaterial. An inducing character is recovered up to
Frobenius conjugation, keeping the scalar on F². -/

namespace LanglandsGaloisGeo.LLCGL2Hitchin.WD

open Module

variable {K V W : Type*} [Field K] [AddCommGroup V] [Module K V]
  [AddCommGroup W] [Module K W] {q : ℕ}
  {x y : V} {z w : W} {a b r s a' b' r' s' : K}

lemma identify_pair (d : finrank K V = 2) (d' : finrank K W = 2)
    (h : LinearIndependent K ![x, y]) (k : LinearIndependent K ![z, w]) :
    ∃ e : V ≃ₗ[K] W, e x = z ∧ e y = w := by
  have hn : Fintype.card (Fin 2) = finrank K V := by simp [d]
  have hn' : Fintype.card (Fin 2) = finrank K W := by simp [d']
  let B := basisOfLinearIndependentOfCardEqFinrank h hn
  let C := basisOfLinearIndependentOfCardEqFinrank k hn'
  have eb : ⇑B = ![x, y] := coe_basisOfLinearIndependentOfCardEqFinrank h hn
  have ec : ⇑C = ![z, w] := coe_basisOfLinearIndependentOfCardEqFinrank k hn'
  let e := B.equiv C (Equiv.refl _)
  have he (i : Fin 2) : e (B i) = C i := by simp [e]
  rw [eb, ec] at he
  exact ⟨e, he 0, he 1⟩

lemma intertwine_pair (d : finrank K V = 2) (h : LinearIndependent K ![x, y])
    {A : End K V} {B : End K W} {e : V ≃ₗ[K] W}
    (hx : e (A x) = B (e x)) (hy : e (A y) = B (e y)) (v : V) : e (A v) = B (e v) := by
  obtain ⟨u, t, rfl⟩ := coordinates d h v
  simp only [map_add, map_smul, hx, hy]

lemma transport_independence (e : V ≃ₗ[K] W) (h : LinearIndependent K ![x, y]) :
    LinearIndependent K ![e x, e y] := by
  have hn : y ≠ 0 := h.ne_zero 1
  refine linearIndependent_fin2.mpr ⟨by simpa using hn, ?_⟩
  change ∀ a : K, a • e y ≠ e x
  exact fun u hu => (linearIndependent_fin2.mp h).2 u (e.injective ((map_smul e u y).trans hu))

lemma eigen_coordinates {A : End K V} (h : LinearIndependent K ![x, y])
    (hx : A x = a • x) (hy : A y = b • y)
    (he : A (r • x + s • y) = a' • (r • x + s • y)) :
    (r ≠ 0 → a' = a) ∧ (s ≠ 0 → a' = b) := by
  rw [map_add, map_smul, map_smul, hx, hy, smul_add, smul_comm a' r, smul_comm a' s,
    smul_smul, smul_smul, smul_smul, smul_smul] at he
  obtain ⟨hr, hs⟩ := h.eq_of_pair he
  exact ⟨fun hn => (mul_left_cancel₀ hn hr).symm, fun hn => (mul_left_cancel₀ hn hs).symm⟩

namespace Datum

/-- Intertwine inertia, Frobenius, and monodromy simultaneously. -/
def Isomorphic (D : Datum K V q) (E : Datum K W q) : Prop :=
  ∃ e : V ≃ₗ[K] W, (∀ v, e (D.T v) = E.T (e v)) ∧ (∀ v, e (D.F v) = E.F (e v)) ∧
    (∀ v, e (D.N v) = E.N (e v))

def Principal (D : Datum K V q) (a r b s : K) : Prop :=
  D.N = 0 ∧ ∃ x y : V, LinearIndependent K ![x, y] ∧
    D.T x = a • x ∧ D.F x = r • x ∧ D.T y = b • y ∧ D.F y = s • y

def Jordan (D : Datum K V q) (a r : K) : Prop :=
  ∃ x : V, LinearIndependent K ![x, D.N x] ∧ D.T x = a • x ∧ D.F x = r • x

def Induction (D : Datum K V q) (a r : K) : Prop :=
  D.N = 0 ∧ ∃ x : V, LinearIndependent K ![x, D.F x] ∧
    D.T x = a • x ∧ D.F (D.F x) = r • x

variable {D : Datum K V q} {E : Datum K W q}

lemma Principal.swap (h : D.Principal a r b s) : D.Principal b s a r := by
  obtain ⟨hn, u, v, hi, hu, fu, hv, fv⟩ := h
  exact ⟨hn, v, u, LinearIndependent.pair_symm_iff.mpr hi, hv, fv, hu, fu⟩

lemma Principal.identify (h : D.Principal a r b s) (k : E.Principal a r b s) :
    D.Isomorphic E := by
  obtain ⟨hn, u, v, hi, hu, fu, hv, fv⟩ := h
  obtain ⟨kn, x, y, ki, hx, fx, hy, fy⟩ := k
  obtain ⟨e, eu, ev⟩ := identify_pair D.dim E.dim hi ki
  refine ⟨e, intertwine_pair D.dim hi ?_ ?_, intertwine_pair D.dim hi ?_ ?_, ?_⟩
  all_goals simp [hu, fu, hv, fv, eu, ev, hx, fx, hy, fy, hn, kn]

lemma Jordan.identify (h : D.Jordan a r) (k : E.Jordan a r) : D.Isomorphic E := by
  obtain ⟨u, hi, hu, fu⟩ := h
  obtain ⟨x, ki, hx, fx⟩ := k
  obtain ⟨e, eu, ev⟩ := identify_pair D.dim E.dim hi ki
  refine ⟨e, intertwine_pair D.dim hi ?_ ?_, intertwine_pair D.dim hi ?_ ?_,
    intertwine_pair D.dim hi ?_ ?_⟩
  all_goals simp [hu, fu, eu, ev, hx, fx, D.inertia_monodromy, E.inertia_monodromy,
    D.frob_monodromy, E.frob_monodromy, D.nil, E.nil]

lemma Induction.identify (h : D.Induction a r) (k : E.Induction a r) : D.Isomorphic E := by
  obtain ⟨hn, u, hi, hu, fu⟩ := h
  obtain ⟨kn, x, ki, hx, fx⟩ := k
  obtain ⟨e, eu, ev⟩ := identify_pair D.dim E.dim hi ki
  refine ⟨e, intertwine_pair D.dim hi ?_ ?_, intertwine_pair D.dim hi ?_ ?_, ?_⟩
  all_goals simp [hu, fu, eu, ev, hx, fx, D.conjugate hu, E.conjugate hx, hn, kn]

lemma Induction.conjugate (h : D.Induction a r) : D.Induction (a ^ q) r := by
  obtain ⟨hn, u, hi, hu, fu⟩ := h
  have ne := D.frob_ne (D.frob_ne (show u ≠ 0 from hi.ne_zero 0))
  refine ⟨hn, D.F u, linearIndependent_fin2.mpr ⟨ne, ?_⟩, D.conjugate hu, ?_⟩
  · change ∀ t : K, t • D.F (D.F u) ≠ D.F u
    exact fun t ht => (linearIndependent_fin2.mp hi).2 t
      (D.frob ((map_smul D.F t (D.F u)).trans ht))
  · rw [fu, map_smul]


lemma map_eigen {e : V ≃ₗ[K] W} {A : End K V} {B : End K W}
    (h : ∀ v, e (A v) = B (e v)) (hx : A x = a • x) : B (e x) = a • e x := by
  rw [← h, hx, map_smul]

lemma joint_eigenvalues (d : finrank K V = 2) (h : LinearIndependent K ![x, y])
    {A B : End K V} (hx : A x = a • x) (fx : B x = r • x)
    (hy : A y = b • y) (fy : B y = s • y) {v : V} (nv : v ≠ 0)
    (hv : A v = a' • v) (fv : B v = r' • v) :
    (a' = a ∧ r' = r) ∨ (a' = b ∧ r' = s) := by
  obtain ⟨u, t, rfl⟩ := coordinates d h v
  have e := eigen_coordinates h hx hy hv
  have f := eigen_coordinates h fx fy fv
  by_cases hn : u = 0
  · have ne : t ≠ 0 := by
      intro ht
      simp [ht, hn] at nv
    exact .inr ⟨e.2 ne, f.2 ne⟩
  exact .inl ⟨e.1 hn, f.1 hn⟩

lemma inertia_ne (h : x ≠ 0) (e : D.T x = a • x) : a ≠ 0 := by
  rintro rfl
  exact h (D.inertia (by rw [e, zero_smul, map_zero]))

theorem principal_iff (h : D.Principal a r b s) (k : E.Principal a' r' b' s') :
    D.Isomorphic E ↔
    (a' = a ∧ r' = r ∧ b' = b ∧ s' = s) ∨ (a' = b ∧ r' = s ∧ b' = a ∧ s' = r) := by
  constructor
  · rintro ⟨e, et, ef, _⟩
    obtain ⟨_, u, v, hi, hu, fu, hv, fv⟩ := h
    obtain ⟨_, p, t, ki, hp, fp, ht, ft⟩ := k
    have he := transport_independence e hi
    have eu := map_eigen et hu
    have ev := map_eigen et hv
    have gu := map_eigen ef fu
    have gv := map_eigen ef fv
    obtain ⟨dt, df⟩ := E.split_det he eu ev gu gv
    obtain ⟨dt', df'⟩ := E.split_det ki hp ht fp ft
    have p₀ : p ≠ 0 := ki.ne_zero 0
    have na := inertia_ne p₀ hp
    have nr := E.eigen_ne p₀ fp
    rcases joint_eigenvalues E.dim he eu gu ev gv p₀ hp fp with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
    · exact .inl ⟨rfl, rfl, mul_left_cancel₀ na (dt'.symm.trans dt),
        mul_left_cancel₀ nr (df'.symm.trans df)⟩
    · exact .inr ⟨rfl, rfl, mul_left_cancel₀ na (dt'.symm.trans (dt.trans (mul_comm _ _))),
        mul_left_cancel₀ nr (df'.symm.trans (df.trans (mul_comm _ _)))⟩
  · rintro (⟨rfl, rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl, rfl⟩)
    · exact h.identify k
    · exact h.swap.identify k

theorem jordan_iff (h : D.Jordan a r) (k : E.Jordan a' r') :
    D.Isomorphic E ↔ a' = a ∧ r' = r := by
  constructor
  · rintro ⟨e, et, ef, en⟩
    obtain ⟨u, hi, hu, fu⟩ := h
    obtain ⟨p, ki, hp, fp⟩ := k
    have he := transport_independence e hi
    rw [en] at he
    have eu := map_eigen et hu
    have gu := map_eigen ef fu
    have ev : E.T (E.N (e u)) = a • E.N (e u) := by rw [E.inertia_monodromy, eu, map_smul]
    have gv : E.F (E.N (e u)) = ((q : K)⁻¹ * r) • E.N (e u) := by
      rw [E.frob_monodromy, gu, map_smul, smul_smul]
    obtain ⟨c, t, rfl⟩ := coordinates E.dim he p
    have hc : c ≠ 0 := by
      intro hz
      apply ki.ne_zero 1
      change E.N (c • e u + t • E.N (e u)) = 0
      simp [hz, E.nil]
    exact ⟨(eigen_coordinates he eu ev hp).1 hc, (eigen_coordinates he gu gv fp).1 hc⟩
  · rintro ⟨rfl, rfl⟩
    exact h.identify k

theorem induction_iff (h : D.Induction a r) (k : E.Induction a' r') :
    D.Isomorphic E ↔ r' = r ∧ (a' = a ∨ a' = a ^ q) := by
  constructor
  · rintro ⟨e, et, ef, _⟩
    obtain ⟨_, u, hi, hu, fu⟩ := h
    obtain ⟨_, p, ki, hp, fp⟩ := k
    have he := transport_independence e hi
    rw [ef] at he
    have eu := map_eigen et hu
    have gu : E.F (E.F (e u)) = r • e u := by rw [← ef, ← ef, fu, map_smul]
    have eq := (E.induced_det ki hp fp).2.symm.trans (E.induced_det he eu gu).2
    refine ⟨neg_injective eq, ?_⟩
    rcases joint_eigenvalues E.dim he eu eu (E.conjugate eu) (E.conjugate eu)
      (ki.ne_zero 0) hp hp with ⟨e', _⟩ | ⟨e', _⟩
    · exact .inl e'
    · exact .inr e'
  · rintro ⟨rfl, rfl | rfl⟩
    · exact h.identify k
    · exact h.conjugate.identify k

/-- Every datum has one of the three presentations used in the isomorphism tests. -/
theorem normal_forms [CharZero K] (D : Datum K V q) :
    (∃ a r b s, D.Principal a r b s) ∨ (∃ a r, D.Jordan a r) ∨
    (∃ a r, D.Induction a r ∧ a ^ q ≠ a) := by
  rcases D.classification with hs | hj | hi
  · obtain ⟨hn, x, y, a, b, r, s, h, ex, ey, fx, fy, _⟩ := hs
    exact .inl ⟨a, r, b, s, hn, x, y, h, ex, fx, ey, fy⟩
  · obtain ⟨x, a, r, h, ex, fx, _⟩ := hj
    exact .inr (.inl ⟨a, r, x, h, ex x, fx⟩)
  · obtain ⟨hn, x, a, r, h, ex, _, fx, ne, _⟩ := hi
    exact .inr (.inr ⟨a, r, ⟨hn, x, h, ex, fx⟩, ne⟩)

end Datum
end LanglandsGaloisGeo.LLCGL2Hitchin.WD
