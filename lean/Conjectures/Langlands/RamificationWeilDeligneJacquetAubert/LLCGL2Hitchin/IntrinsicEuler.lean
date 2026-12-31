
import Conjectures.Langlands.RamificationWeilDeligneJacquetAubert.LLCGL2Hitchin.OperatorTwists
import Mathlib.LinearAlgebra.Charpoly.ToMatrix


/-! Compute the inverse L polynomial intrinsically, by restricting actual
geometric Frobenius to the inertia invariants in the kernel of monodromy. -/


noncomputable section
open Polynomial Module
namespace LanglandsGaloisGeo.LLCGL2Hitchin

open DepthZero
namespace WD.Datum

variable {K V : Type*} [Field K] [AddCommGroup V] [Module K V] {q : ℕ}
  {D : Datum K V q} {v w : V} {a c r s : K}

def fixedKer (D : Datum K V q) : Submodule K V :=
  LinearMap.ker (D.T - 1) ⊓ LinearMap.ker D.N

lemma mem_fixed {v : V} : v ∈ D.fixedKer ↔ D.T v = v ∧ D.N v = 0 := by
  simp [fixedKer, sub_eq_zero]

variable [CharZero K]

lemma stable (D : Datum K V q) (v : V) (h : v ∈ D.fixedKer) : D.F v ∈ D.fixedKer := by
  obtain ⟨ht, hn⟩ := mem_fixed.mp h
  have hq := D.size
  have nq : (q : K) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  have eq := D.frob_monodromy v
  rw [hn, map_zero, eq_comm] at eq
  exact mem_fixed.mpr ⟨by simpa using D.conjugate (a := 1) (by simpa using ht),
    (smul_eq_zero.mp eq).resolve_left (inv_ne_zero nq)⟩

variable [FiniteDimensional K V]

def inverseL (D : Datum K V q) : K[X] :=
  (D.F.restrict D.stable).charpoly.reverse

lemma L_zero (h : ∀ v ∈ D.fixedKer, v = 0) : D.inverseL = 1 := by
  have hr : finrank K D.fixedKer = 0 := Submodule.finrank_eq_zero.mpr
    (eq_bot_iff.mpr fun v hv => h v hv)
  let B := finBasisOfFinrankEq K D.fixedKer hr
  rw [inverseL, ← LinearMap.charpoly_toMatrix _ B, Matrix.reverse_charpoly,
    Matrix.charpolyRev, Matrix.det_isEmpty]

lemma L_line (hv : v ≠ 0) (hm : v ∈ D.fixedKer) (hf : D.F v = r • v)
    (h : ∀ w ∈ D.fixedKer, ∃ t : K, t • v = w) :
    D.inverseL = 1 - C r * X := by
  have he : D.fixedKer = Submodule.span K {v} := le_antisymm
    (fun y hy => Submodule.mem_span_singleton.mpr (h y hy))
    (Submodule.span_le.mpr (Set.singleton_subset_iff.mpr hm))
  have hr : finrank K D.fixedKer = 1 := by rw [he]; exact finrank_span_singleton hv
  let B := finBasisOfFinrankEq K D.fixedKer hr
  have act (x : D.fixedKer) : D.F.restrict D.stable x = r • x := by
    apply Subtype.ext
    change D.F x.val = r • x.val
    obtain ⟨t, ht⟩ := h _ x.property
    rw [← ht, map_smul, hf, smul_comm]
  rw [inverseL, ← LinearMap.charpoly_toMatrix _ B, Matrix.reverse_charpoly,
    Matrix.charpolyRev, Matrix.det_fin_one]
  simp only [Matrix.sub_apply, Matrix.one_apply, Matrix.smul_apply, Matrix.map_apply,
    LinearMap.toMatrix_apply, act]
  simp

lemma L_plane (hi : LinearIndependent K ![v,w]) (hv : v ∈ D.fixedKer)
    (hw : w ∈ D.fixedKer) (fv : D.F v = r • v) (fw : D.F w = s • w) :
    D.inverseL = (1 - C r * X) * (1 - C s * X) := by
  let x : D.fixedKer := ⟨v,hv⟩
  let y : D.fixedKer := ⟨w,hw⟩
  have hk : LinearIndependent K ![x,y] := by
    apply LinearIndependent.of_comp D.fixedKer.subtype
    convert hi using 1
    ext i
    fin_cases i <;> rfl
  have he : Fintype.card (Fin 2) = finrank K D.fixedKer :=
    le_antisymm hk.fintype_card_le_finrank
      (D.fixedKer.finrank_le.trans (by simp [D.dim]))
  let B := basisOfLinearIndependentOfCardEqFinrank hk he
  have hb : ⇑B = ![x,y] := coe_basisOfLinearIndependentOfCardEqFinrank hk he
  have hx : D.F.restrict D.stable (B 0) = r • B 0 := by rw [hb]; exact Subtype.ext fv
  have hy : D.F.restrict D.stable (B 1) = s • B 1 := by rw [hb]; exact Subtype.ext fw
  rw [inverseL, ← LinearMap.charpoly_toMatrix _ B, Matrix.reverse_charpoly,
    Matrix.charpolyRev, Matrix.det_fin_two]
  simp only [Matrix.sub_apply, Matrix.one_apply, Matrix.smul_apply, Matrix.map_apply,
    LinearMap.toMatrix_apply, hx, hy]
  simp

omit [CharZero K] [FiniteDimensional K V] in
lemma fixed_coordinates (hi : LinearIndependent K ![v,w]) (tv : D.T v = a • v)
    (tw : D.T w = c • w) {u : V} (hu : u ∈ D.fixedKer) :
    ∃ i j : K, i • v + j • w = u ∧ (a ≠ 1 → i = 0) ∧ (c ≠ 1 → j = 0) := by
  obtain ⟨i, j, rfl⟩ := coordinates D.dim hi u
  have eq := (mem_fixed.mp hu).1
  obtain ⟨h, k⟩ := eigen_coordinates (a' := 1) hi tv tw (r := i) (s := j)
    (by rw [one_smul]; exact eq)
  exact ⟨i, j, rfl, fun ne => Classical.byContradiction fun hn => ne (h hn).symm,
    fun ne => Classical.byContradiction fun hn => ne (k hn).symm⟩

lemma L_none (hi : LinearIndependent K ![v,w]) (tv : D.T v = a • v)
    (tw : D.T w = c • w) (ha : a ≠ 1) (hc : c ≠ 1) : D.inverseL = 1 := by
  apply L_zero
  intro u hu
  obtain ⟨i, j, rfl, e, f⟩ := fixed_coordinates hi tv tw hu
  simp [e ha, f hc]

lemma L_mixed (hn : D.N = 0) (hi : LinearIndependent K ![v,w]) (tv : D.T v = (1:K) • v)
    (tw : D.T w = c • w) (hc : c ≠ 1) (fv : D.F v = r • v) :
    D.inverseL = 1 - C r * X := by
  apply L_line (hi.ne_zero 0) (mem_fixed.mpr (by simp [tv, hn])) fv
  intro u hu
  obtain ⟨i, j, rfl, _, f⟩ := fixed_coordinates hi tv tw hu
  exact ⟨i, by simp [f hc]⟩

variable {b : Scale q K} {G : GaussData q K}

open scoped Classical in
omit [CharZero K] in
lemma euler_test (hg : G.wild = 0) (x : Tame q K) :
    euler G x = if x.2.val.val = 1 then 1 - C x.1.val * X else 1 := by
  classical
  have h : x.2.val.val = 1 ↔ x.2 = 1 :=
    ⟨fun e => Subtype.ext (Units.ext e), fun e => by rw [e]; rfl⟩
  simp [euler, conductor, hg, h]

lemma L_direct (hg : G.wild = 0) (x y : Tame q K)
    (h : D.Principal x.2.val.val x.1.val y.2.val.val y.1.val) :
    D.inverseL = euler G x * euler G y := by
  classical
  obtain ⟨hn, v, w, hi, tv, fv, tw, fw⟩ := h
  rw [euler_test hg, euler_test hg]
  split
  next hx =>
    rw [hx] at tv
    split
    next hy =>
      rw [hy] at tw
      exact L_plane hi (mem_fixed.mpr (by simp [tv, hn]))
        (mem_fixed.mpr (by simp [tw, hn])) fv fw
    next hy =>
      rw [mul_one]
      exact L_mixed hn hi tv tw hy fv
  next hx =>
    rw [one_mul]
    split
    next hy =>
      rw [hy] at tw
      exact L_mixed hn (LinearIndependent.pair_symm_iff.mpr hi) tw tv hx fw
    next hy => exact L_none hi tv tw hx hy

lemma L_special (hg : G.wild = 0) (x : Tame q K)
    (h : D.Jordan x.2.val.val (x.1.val * b.t.val)) :
    D.inverseL = euler G (x * ur b.t⁻¹) := by
  classical
  obtain ⟨v, hi, tv, fv⟩ := h
  have tn : D.T (D.N v) = x.2.val.val • D.N v := by
    rw [D.inertia_monodromy, tv, map_smul]
  rw [euler_test hg]
  simp only [ur, Prod.snd_mul, mul_one, Prod.fst_mul, Units.val_mul]
  split
  next ht =>
    have ne : D.N v ≠ 0 := hi.ne_zero 1
    have he : D.F (D.N v) = (x.1.val * (b.t⁻¹).val) • D.N v := by
      rw [D.frob_monodromy, fv, map_smul, smul_smul, ← b.sq_eq, sq, mul_inv,
        mul_left_comm, mul_assoc, inv_mul_cancel₀ b.t.ne_zero, mul_one, Units.val_inv_eq_inv_val]
    refine L_line ne (mem_fixed.mpr ⟨by rw [tn, ht, one_smul], D.nil v⟩) he ?_
    intro w hw
    obtain ⟨i, j, rfl⟩ := coordinates D.dim hi w
    have hz := (mem_fixed.mp hw).2
    rw [map_add, map_smul, map_smul, D.nil, smul_zero, add_zero] at hz
    exact ⟨j, by rw [(smul_eq_zero.mp hz).resolve_right ne, zero_smul, zero_add]⟩
  next ht => exact L_none hi tv tn ht ht

theorem Realizes.euler_eq {p : Parameter q K} (h : D.Realizes b p) (hg : G.wild = 0) :
    D.inverseL = arithmeticLInv b G p := by
  cases h with
  | split x y h => exact L_direct hg x y h
  | special x h => exact L_special hg x h
  | induced r a ha hr h =>
    obtain ⟨_, v, hi, tv, _⟩ := h
    have hn := power_ne hr
    have ne : a.val ≠ 1 := fun e => hn (by rw [e, one_pow])
    have ne' : a.val ^ q ≠ 1 := by
      intro e
      have he : (a.val ^ q) ^ q = a.val := by
        rw [← Units.val_pow_eq_pow_val, ← Units.val_pow_eq_pow_val, ha]
      exact ne (by rw [← he, e, one_pow])
    exact L_none hi tv (D.conjugate tv) ne ne'

theorem twisted_L {π : Label b} (h : D.Realizes b (correspond π)) (hg : G.wild = 0)
    (z : Tame q K) : labelLInv G (π.twist z) = (D.tensor z).inverseL := by
  rw [match_LInv, correspond_twist, (h.tensor z).euler_eq hg]

end WD.Datum
end LanglandsGaloisGeo.LLCGL2Hitchin

