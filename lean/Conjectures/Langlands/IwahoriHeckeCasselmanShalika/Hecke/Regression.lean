
import Conjectures.Langlands.IwahoriHeckeCasselmanShalika.Hecke.Ring
import Mathlib.GroupTheory.Perm.Fin

/-! Concrete checks of multiplicity, order and change of level in S₃. -/


noncomputable section
namespace LFInfra.Hecke.Regression

open scoped Classical

abbrev S := Equiv.Perm (Fin 3)
abbrev D : Submonoid S := ⊤
abbrev H := MulAction.stabilizer S (0 : Fin 3)
abbrev J : Subgroup S := ⊥
abbrev K := MulAction.stabilizer S (1 : Fin 3)
abbrev L : Subgroup S := ⊤

def s : S := Equiv.swap 0 1
def t : S := Equiv.swap 0 2
def r : S := Equiv.swap 1 2
def lift (x : S) : D := ⟨x, trivial⟩

local instance triple (A B : Subgroup S) : IsHeckeTriple D A B := by
  refine ⟨le_top, le_top, ⟨?_, ?_⟩, fun _ _ => ⟨?_, ?_⟩⟩ <;>
    exact Subgroup.isFiniteRelIndex_of_finiteIndex

open scoped Hecke

theorem alternatives (a : S) (ha : a ∈ H) : a = 1 ∨ a = r := by
  change a 0 = 0 at ha
  have p : a 1 ≠ 0 := ha ▸ a.injective.ne (by decide : (1 : Fin 3) ≠ 0)
  have q : a 2 ≠ 0 := ha ▸ a.injective.ne (by decide : (2 : Fin 3) ≠ 0)
  have w : a 1 ≠ a 2 := a.injective.ne (by decide)
  have enum : ∀ i j : Fin 3, i ≠ 0 → j ≠ 0 → i ≠ j →
      (i = 1 ∧ j = 2) ∨ (i = 2 ∧ j = 1) := by decide
  rcases enum _ _ p q w with ⟨i, j⟩ | ⟨i, j⟩
  · left
    apply Equiv.Perm.ext
    simp only [Fin.forall_fin_succ]
    exact ⟨ha, i, j, fun a => Fin.elim0 a⟩
  · right
    apply Equiv.Perm.ext
    simp only [Fin.forall_fin_succ]
    exact ⟨ha, i, j, fun a => Fin.elim0 a⟩

theorem not_normal : ¬ H.Normal := by
  intro hn
  have e := hn.conj_mem r (by change r 0 = 0; decide) s
  exact (by decide : (s * r * s⁻¹) 0 ≠ 0) e

def q (B : Subgroup S) (a : S) : S ⧸ B := QuotientGroup.mk a

theorem qH (a b : S) : q H a = q H b ↔ a 0 = b 0 := by
  rw [q, q, QuotientGroup.eq]
  change a.symm (b 0) = 0 ↔ _
  rw [Equiv.symm_apply_eq, eq_comm]

theorem qJ (a b : S) : q J a = q J b ↔ a = b := by
  rw [q, q, QuotientGroup.eq, Subgroup.mem_bot, inv_mul_eq_one]

theorem two_pieces (B : Subgroup S) (x : S) :
    (pieces_finite H B (lift x)).toFinset = {q B x, q B (r * x)} := by
  ext y
  rw [Set.Finite.mem_toFinset, pieces_eq_orbit, MulAction.mem_orbit_iff,
    Finset.mem_insert, Finset.mem_singleton]
  constructor
  · rintro ⟨⟨a, ha⟩, rfl⟩
    rcases alternatives a ha with e | e
    · left
      change q B (a * x) = q B x
      rw [e, one_mul]
    · right
      change q B (a * x) = q B (r * x)
      rw [e]
  · rintro (rfl | rfl)
    · exact ⟨1, one_smul _ _⟩
    · exact ⟨⟨r, by change r 0 = 0; decide⟩, rfl⟩

theorem pair_sum {V : Type*} [AddCommMonoid V] (B : Subgroup S) (x : S)
    (h : q B x ≠ q B (r * x)) (u : S ⧸ B → V) :
    ∑ z ∈ (pieces_finite H B (lift x)).toFinset, u z = u (q B x) + u (q B (r * x)) := by
  rw [two_pieces, Finset.sum_pair h]

theorem one_piece (B : Subgroup S) (x : S) :
    (pieces_finite J B (lift x)).toFinset = {q B x} := by
  ext y
  rw [Set.Finite.mem_toFinset, pieces_eq_orbit, MulAction.mem_orbit_iff, Finset.mem_singleton]
  constructor
  · rintro ⟨⟨a, ha⟩, rfl⟩
    change q B (a * x) = q B x
    rw [Subgroup.mem_bot.mp ha, one_mul]
  · rintro rfl
    exact ⟨1, one_smul _ _⟩

def δ (B : Subgroup S) (a : S) : S ⧸ B →₀ ℤ := Finsupp.single (q B a) 1

theorem shift_delta (B : Subgroup S) (a b : S) :
    shift (δ B b) a = δ B (a * b) :=
  Finsupp.equivMapDomain_single _ _ _

theorem shift_one (B : Subgroup S) (a : S) :
    shift (unitKernel ℤ B).val a = δ B a := by
  change shift (δ B 1) a = _
  rw [shift_delta, mul_one]

def T : HeckeRing D H ℤ := basisElt ℤ H H (lift s)

theorem two_shifts {B : Subgroup S} (g : Kernel ℤ H B) :
    (conv (expand T) g).val = shift g.val s + shift g.val t := by
  have h : q H s ≠ q H (r * s) := fun e => (by decide : s 0 ≠ (r * s) 0) ((qH _ _).mp e)
  rw [conv_val, T, weigh_basis, pair_sum _ _ h]
  exact congrArg₂ (· + ·) ((shift_right g).out s)
    (((shift_right g).out (r * s)).trans ((shift_right g).congr ((qH _ _).mpr (by decide))))

theorem T_val : (expand T).val = δ H s + δ H t := by
  rw [← conv_unit (expand T), two_shifts, shift_one, shift_one]

theorem quadratic : T ^ 2 = 2 * (1 : HeckeRing D H ℤ) + T := by
  rw [pow_two, two_mul]
  apply expand_injective
  rw [expand_mul, map_add, map_add, expand_one]
  apply Subtype.ext
  change (conv (expand T) (expand T)).val = δ H 1 + δ H 1 + (expand T).val
  rw [two_shifts, T_val]
  have add (a : S) : shift (δ H s + δ H t) a = δ H (a * s) + δ H (a * t) := by
    rw [← shift_delta, ← shift_delta]
    exact (Finsupp.domLCongr (R := ℤ) (MulAction.toPerm a)).map_add _ _
  have eq (a b : S) (h : a 0 = b 0) : δ H a = δ H b := by
    unfold δ
    rw [(qH _ _).mpr h]
  rw [add, add, eq (s * s) 1 (by decide), eq (s * t) t (by decide),
    eq (t * s) s (by decide), eq (t * t) 1 (by decide)]
  ac_rfl

theorem T_ne_one : T ≠ 1 := by
  intro h
  have k := T_val
  rw [h, expand_one] at k
  have e := congrArg (fun f : S ⧸ H →₀ ℤ => f (q H 1)) k
  change δ H 1 (q H 1) = (δ H s + δ H t) (q H 1) at e
  rw [δ, Finsupp.single_eq_same, Finsupp.add_apply, δ, δ,
    Finsupp.single_eq_of_ne (mt (qH 1 s).mp (by decide)),
    Finsupp.single_eq_of_ne (mt (qH 1 t).mp (by decide)), add_zero] at e
  exact one_ne_zero e

def point (a : S) : HeckeRing D J ℤ := basisElt ℤ J J (lift a)

theorem one_shift (a : S) {B : Subgroup S} (g : Kernel ℤ J B) :
    (conv (expand (point a)) g).val = shift g.val a := by
  rw [conv_val, point, weigh_basis, one_piece, Finset.sum_singleton]
  exact (shift_right g).out a

theorem point_val (a : S) : (expand (point a)).val = δ J a := by
  rw [← conv_unit (expand (point a)), one_shift, shift_one]

/-- Check the order of multiplication as well as the inequality. -/
theorem point_mul (a b : S) : point a * point b = point (a * b) := by
  apply expand_injective
  rw [expand_mul]
  apply Subtype.ext
  rw [one_shift, point_val, point_val, shift_delta]

theorem noncommuting : point s * point t ≠ point t * point s := by
  rw [point_mul, point_mul]
  intro h
  have e := congrArg (fun f => (expand f).val (q J (s * t))) h
  change (expand (point (s * t))).val _ = (expand (point (t * s))).val _ at e
  have ne : s * t ≠ t * s := fun p => (by decide : (s * t) 0 ≠ (t * s) 0)
    (congrArg (fun a : S => a 0) p)
  rw [point_val, point_val, δ, δ, Finsupp.single_eq_same,
    Finsupp.single_eq_of_ne (mt (qJ _ _).mp ne)] at e
  exact one_ne_zero e

theorem distinct : H ≠ J ∧ J ≠ K ∧ H ≠ K ∧ K ≠ L ∧ H ≠ L ∧ J ≠ L := by
  have hr : r ∈ H := by change r 0 = 0; decide
  have kt : t ∈ K := by change t 1 = 1; decide
  have jr : r ∉ J := fun e => (by decide : r 1 ≠ (1 : S) 1)
    (congrArg (fun a : S => a 1) (Subgroup.mem_bot.mp e))
  have jt : t ∉ J := fun e => (by decide : t 0 ≠ (1 : S) 0)
    (congrArg (fun a : S => a 0) (Subgroup.mem_bot.mp e))
  have kr : r ∉ K := (by decide : r 1 ≠ 1)
  have ht : t ∉ H := (by decide : t 0 ≠ 0)
  exact ⟨fun e => jr (e ▸ hr), fun e => jt (e.symm ▸ kt), fun e => kr (e ▸ hr),
    fun e => kr (e.symm ▸ (show r ∈ L from trivial)),
    fun e => ht (e.symm ▸ (show t ∈ L from trivial)),
    fun e => jr (e.symm ▸ (show r ∈ L from trivial))⟩

def f := basisElt ℤ H J (lift 1)
def g := basisElt ℤ J K (lift s)
def h := basisElt ℤ K L (lift t)

theorem mixed_action {V : Type*} [AddCommGroup V] [Module ℤ V] (ρ : Representation ℤ S V) :
    action ρ (mixed f g) = (action ρ f).comp (action ρ g) := action_mixed ρ f g

theorem mixed_four : mixed (mixed f g) h = mixed f (mixed g h) := mixed_assoc f g h

def trivialRep := Representation.trivial ℤ S ℤ
def v : fixed trivialRep K := ⟨1, fun _ _ => rfl⟩

theorem mixed_value : (action trivialRep (mixed f g) v).val = 2 := by
  have ne : q J 1 ≠ q J (r * 1) := by
    rw [ne_eq, qJ, mul_one]
    exact fun e => (by decide : (1 : S) 1 ≠ r 1) (congrArg (fun a : S => a 1) e)
  rw [mixed_action, LinearMap.comp_apply, f, action_basis, pair_sum _ _ ne]
  change (action trivialRep g v).val + (action trivialRep g v).val = 2
  rw [g, action_basis, one_piece, Finset.sum_singleton]
  rfl

end LFInfra.Hecke.Regression
