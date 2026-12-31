
import Conjectures.Langlands.IwahoriHeckeCasselmanShalika.GodementJacquetCS.HermiteMatrix


/-!
# The integral Hermite cells

Row i has n-1-i free entries, each with q^(m i) choices. The dependent
function encoding these choices is identified with precisely the finite
index used in the determinant-shell calculation.
-/

noncomputable section
open Finset Matrix
namespace LanglandsAutomorphic.GodementJacquetCS.GJ.DVR
open Whittaker
variable {F : Type*} [Field F] {n : ℕ} (D : DVR F)

def digit (m : ℕ) (i : Fin (D.q ^ m)) : F :=
  D.reduce m ((D.digits_exist m).choose i)

theorem digit_integral (m : ℕ) (i : Fin (D.q ^ m)) : D.digit m i ∈ D.O :=
  D.reduce_integral (Int.natCast_nonneg m) ((D.digits_exist m).choose_spec.integral i)

theorem digit_fixed (m : ℕ) (i : Fin (D.q ^ m)) :
    D.reduce m (D.digit m i) = D.digit m i := D.reduce_fixed _ _

theorem digit_inj (m : ℕ) : Function.Injective (D.digit m) :=
  fun i j h => (D.digits_exist m).choose_spec.unique i j ((D.reduce_iff _ _ _).mp h)

theorem digit_cover (m : ℕ) (a : F) (ha : a ∈ D.O) (he : D.reduce m a = a) :
    ∃ i, D.digit m i = a := by
  obtain ⟨i,hi⟩ := (D.digits_exist m).choose_spec.cover _ ha
  exact ⟨i, ((D.reduce_iff _ _ _).mpr hi).symm.trans he⟩

abbrev Entries (m : Fin n → ℕ) := ∀ i : Fin n, ↥(Ioi i) → Fin (D.q ^ m i)

theorem entries_card (m : Fin n → ℕ) : Fintype.card (D.Entries m) = D.q ^ digits m := by
  rw [Fintype.card_pi, digits, ← prod_pow_eq_pow_sum]
  refine prod_congr rfl fun i _ => ?_
  rw [Fintype.card_fun, Fintype.card_coe, Fintype.card_fin, Fin.card_Ioi, ← pow_mul, Nat.mul_comm]

def encode (m : Fin n → ℕ) : D.Entries m ≃ Fin (D.q ^ digits m) :=
  Fintype.equivFinOfCardEq (D.entries_card m)

def entryMatrix (m : Fin n → ℕ) (u : D.Entries m) : Mat n F :=
  Matrix.of fun i j => if hij : i < j then D.digit (m i) (u i ⟨j,mem_Ioi.mpr hij⟩)
    else if i = j then D.π ^ (m i) else 0

theorem entry_normal (m : Fin n → ℕ) (u : D.Entries m) :
    D.Normal (fun i => (m i : ℤ)) (D.entryMatrix m u) := by
  constructor
  · intro i j h
    simp [entryMatrix, not_lt_of_ge h.le, h.ne']
  · intro i; simp [entryMatrix]
  · intro i j h
    simp [entryMatrix, h, digit_fixed]

def basis (m : Fin n → ℕ) (u : D.Entries m) : GroupOf n F :=
  GeneralLinearGroup.mkOfDetNeZero (D.entryMatrix m u) (D.entry_normal m u).ne

theorem basis_normal (m : Fin n → ℕ) (u : D.Entries m) :
    D.Normal (fun i => (m i : ℤ)) (D.basis m u).val := D.entry_normal m u

theorem basis_integral (m : Fin n → ℕ) (u : D.Entries m) :
    integral D.O (D.basis m u) := by
  intro i j
  change D.entryMatrix m u i j ∈ D.O
  rw [entryMatrix, Matrix.of_apply]
  split
  · exact D.digit_integral _ _
  · split
    · exact D.O.pow_mem D.res.uniformizer _
    · simp

theorem basis_injective (m : Fin n → ℕ) : Function.Injective (D.basis m) := by
  intro u v h
  funext i j
  apply D.digit_inj (m i)
  have ht := congrArg (fun g : GroupOf n F => g.val i j.val) h
  change D.entryMatrix m u i j.val = D.entryMatrix m v i j.val at ht
  simpa [entryMatrix, mem_Ioi.mp j.property] using ht

theorem basis_cover {m : Fin n → ℕ} {g : GroupOf n F}
    (h : D.Normal (fun i => (m i : ℤ)) g.val) (hi : integral D.O g) :
    ∃ u, D.basis m u = g := by
  have hrow (i : Fin n) : ∃ f : ↥(Ioi i) → Fin (D.q ^ m i),
      ∀ j, D.digit (m i) (f j) = g.val i j.val :=
    Classical.skolem.mp fun (j : ↥(Ioi i)) => D.digit_cover _ _ (hi i j.val)
      (h.upper _ _ (mem_Ioi.mp j.property))
  obtain ⟨u,hu⟩ := Classical.skolem.mp hrow
  refine ⟨u, Units.ext ?_⟩
  change D.entryMatrix m u = g.val
  ext i j
  rw [entryMatrix, Matrix.of_apply]
  split
  · next hij => exact hu i ⟨j,mem_Ioi.mpr hij⟩
  · next hij =>
    split
    · next h' => subst j; simpa using (h.diag i).symm
    · next h' => exact (h.lower i j (by omega)).symm

/-- Matrix representative indexed by the exact sigma type in Cartan. -/
def representative (d : ℕ) (x : Hermite n D.q d) : GroupOf n F :=
  D.basis x.1.val ((D.encode x.1.val).symm x.2)

theorem representative_normal (d : ℕ) (x : Hermite n D.q d) :
    D.Normal (fun i => (x.1.val i : ℤ)) (D.representative d x).val :=
  D.basis_normal _ _

theorem representative_integral (d : ℕ) (x : Hermite n D.q d) :
    integral D.O (D.representative d x) := D.basis_integral _ _

theorem representative_det (d : ℕ) (x : Hermite n D.q d) :
    (D.representative d x).val.det = D.π ^ d := by
  rw [(D.representative_normal d x).det]
  simp only [zpow_natCast,prod_pow_eq_pow_sum,(in_degree _ _).mp x.1.property]

theorem representative_unique {d : ℕ} {x y : Hermite n D.q d}
    (h : (D.representative d x)⁻¹ * D.representative d y ∈ compact D.O n) : x = y := by
  obtain ⟨m,u⟩ := x
  obtain ⟨l,v⟩ := y
  obtain ⟨he,hg⟩ := (D.representative_normal d _).unique (D.representative_normal d _) h
  have hml : m = l := by
    apply Subtype.ext
    funext i
    exact Int.ofNat_inj.mp (congrFun he i)
  subst l
  have huv : u = v := (D.encode m.val).symm.injective (D.basis_injective m.val hg)
  rw [huv]

end LanglandsAutomorphic.GodementJacquetCS.GJ.DVR
