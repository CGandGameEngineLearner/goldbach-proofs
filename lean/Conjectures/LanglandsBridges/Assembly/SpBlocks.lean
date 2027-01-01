import Conjectures.LanglandsBridges.UnitaryParameterExtensionClassification.Stabilizer
import Conjectures.LanglandsBridges.UnitaryParameterExtensionClassification.OnSimple
import Conjectures.LanglandsBridges.UnitaryParameterExtensionClassification.Multiplicity
import Conjectures.LanglandsBridges.UnitaryParameterExtensionClassification.RedSS
import Conjectures.Liuxiv.TypeCDReciprocityRecognition

/-! liuxiv:2612.0205v4, Proposition 6.6 (pp. 73, 77). Apply the actual
orthogonal specialization of the community stabilizer theorem. `standard`
is built by splitting off constituents and computing Hom dimensions; no
multiplicity or self-duality hypotheses on the constituents are needed. -/

open UPEC Liuxiv.TypeCDReciprocityRecognition
open scoped Matrix Classical
namespace LiuSpBlocks
noncomputable section
variable {k H : Type} [Field k] [Group H] {n : ℕ}

/-- A finite special orthogonal centralizer already controls the full isometry
centralizer in odd dimension: negate matrices of determinant -1. -/
theorem orthogonal_finite (r : H →* Mat k (2*n+1)) (B : Mat k (2*n+1)) (u : IsUnit B)
    (fin : {X : Mat k (2*n+1) | X ∈ IsomSet r B B ∧ X.det = 1}.Finite) :
    (IsomSet r B B).Finite := by
  let Z := {X : Mat k (2*n+1) | X ∈ IsomSet r B B ∧ X.det = 1}
  apply (fin.union (fin.image (fun X => -X))).subset
  intro X hx
  have hdet := congrArg Matrix.det hx.2.2
  rw [Matrix.det_mul, Matrix.det_mul, Matrix.det_transpose] at hdet
  have hn := (Matrix.isUnit_iff_isUnit_det B).mp u
  have eq : X.det ^ 2 = 1 := by
    apply mul_right_cancel₀ hn.ne_zero
    rw [one_mul, sq, mul_assoc, mul_comm X.det B.det, ← mul_assoc]
    exact hdet
  rcases sq_eq_one_iff.mp eq with h | h
  · exact Or.inl ⟨hx,h⟩
  · refine Or.inr ⟨-X,⟨⟨hx.1.neg,?_,?_⟩,?_⟩,neg_neg _⟩
    · intro g; simp [hx.2.1 g]
    · simp [hx.2.2]
    · rw [Matrix.det_neg, Fintype.card_fin, pow_add, pow_mul, h]
      ring

structure Block (k H : Type) [Field k] [Group H] where
  dim : ℕ
  pos : 0 < dim
  rep : H →* Mat k dim
  irr : Irr rep

variable [IsAlgClosed k]

def isoBlocks (k H : Type) [Field k] [Group H] [IsAlgClosed k] : Setoid (Block k H) where
  r a b := Mult a.rep b.rep ≠ 0
  iseqv := {
    refl := fun a => by rw [mult_self a.irr a.pos]; exact one_ne_zero
    symm := fun {a b} h => by rw [mult_symm b.irr a.irr]; exact h
    trans := by
      intro a b c hab hbc
      obtain ⟨X,hX,nX⟩ := mult_ne_zero_iff.mp hab
      obtain ⟨Y,hY,nY⟩ := mult_ne_zero_iff.mp hbc
      obtain ⟨Z,_,hZX,_⟩ := hom_inverse a.irr b.irr hX nX
      refine mult_ne_zero_iff.mpr ⟨X * Y, hom_mul hX hY, ?_⟩
      intro h
      have e := congrArg (fun W => Z * W) h
      simp only [← Matrix.mul_assoc, hZX, Matrix.one_mul, Matrix.mul_zero] at e
      exact nY e }

abbrev Class (k H : Type) [Field k] [Group H] [IsAlgClosed k] := Quotient (isoBlocks k H)

def cls (a : Block k H) : Class k H := Quotient.mk (isoBlocks k H) a

theorem cls_eq (a b : Block k H) : cls a = cls b ↔ Mult a.rep b.rep ≠ 0 := Quotient.eq

theorem untwisted (H : Type) [Group H] : Twist (MonoidHom.id H) 1 :=
  ⟨fun x => by simp,by simp⟩

def dual : Class k H → Class k H := Quotient.map
  (fun a => (⟨a.dim,a.pos,Dual (MonoidHom.id H) a.rep,irr_dual (untwisted H) a.irr⟩ : Block k H))
  (by
    intro a b h
    change Mult (Dual (MonoidHom.id H) a.rep) (Dual (MonoidHom.id H) b.rep) ≠ 0
    rw [mult_dual_dual (untwisted H) a.irr b.irr];exact h)

def degree : Class k H → ℕ := Quotient.lift Block.dim (by
  intro a b e
  obtain ⟨X,hX,nX⟩ := mult_ne_zero_iff.mp (show Mult a.rep b.rep ≠ 0 from e)
  exact hom_dim_eq a.irr b.irr hX nX)

theorem exists_constituents (r : H →* Mat k n) (ss : SS r) (E : Mat k n) (p : Proj r E) :
    ∃ V : Multiset (Class k H), ∀ a : Block k H, V.count (cls a) = MultOn r E a.rep := by
  by_cases z : E = 0
  · refine ⟨0,fun a => ?_⟩
    rw [Multiset.count_zero]
    symm
    by_contra ne
    obtain ⟨X,hX,nX⟩ := multOn_ne_zero_iff.mp ne
    have e := (mem_on.mp hX).2
    rw [z, Matrix.zero_mul] at e
    exact nX e.symm
  obtain ⟨m,hm,b,hb,i,hi,ni⟩ := exists_simple_on (r := r) p z
  obtain ⟨q,hq⟩ := exists_cut ss p hb hi ni
  obtain ⟨V,hV⟩ := exists_constituents r ss (E - i * q) (hq.rem p)
  let B : Block k H := ⟨m,hm,b,hb⟩
  refine ⟨cls B ::ₘ V,fun a => ?_⟩
  rw [hq.mult p a.rep, ← hV a]
  by_cases e : cls B = cls a
  · obtain ⟨X,hX,nX⟩ := mult_ne_zero_iff.mp ((cls_eq B a).mp e)
    rw [e, Multiset.count_cons_self, mult_eq_one hb a.irr hX nX]
  · have h0 : Mult b a.rep = 0 := not_not.mp (mt (cls_eq B a).mpr e)
    rw [Multiset.count_cons_of_ne (Ne.symm e), h0, add_zero]
termination_by MultOn r E r
decreasing_by exact hq.lt p hm

def standard (r : H →* Mat k n) (ss : SS r) : Multiset (Class k H) :=
  (exists_constituents r ss 1 (Proj.one r)).choose

theorem standard_count (r : H →* Mat k n) (ss : SS r) (a : Block k H) :
    (standard r ss).count (cls a) = Mult r a.rep := by
  rw [standard, (exists_constituents r ss 1 (Proj.one r)).choose_spec a, multOn_one]

variable [CharZero k]

theorem standard_properties (r : H →* Mat k (2*n+1)) (ss : SS r)
    (B : Mat k (2*n+1)) (u : IsUnit B) (sym : Bᵀ = B) (inv : ∀ g, (r g)ᵀ * B * r g = B)
    (fin : {X : Mat k (2*n+1) | X ∈ IsomSet r B B ∧ X.det = 1}.Finite) :
    (∀ t, (standard r ss).count t ≤ 1) ∧ (∀ t ∈ standard r ss, dual t = t) := by
  have pair : Pair (MonoidHom.id H) 1 r 1 B := ⟨u,inv,by simp [sym]⟩
  have main := (finite_iff_elliptic (untwisted H) (one_mul 1) ss pair).mp (orthogonal_finite r B u fin)
  constructor
  · intro t
    induction t using Quotient.inductionOn with
    | _ a =>
      rw [← show cls a = Quotient.mk (isoBlocks k H) a from rfl, standard_count]
      by_cases hz : Mult r a.rep = 0
      · exact hz.le.trans (Nat.zero_le _)
      exact (main _ a.pos a.rep a.irr hz).1.le
  · intro t
    induction t using Quotient.inductionOn with
    | _ a =>
      intro h
      have hm : Mult r a.rep ≠ 0 := by
        rw [← standard_count r ss a]; exact (Multiset.count_pos.mpr h).ne'
      have sign := (main _ a.pos a.rep a.irr hm).2
      apply Quotient.sound
      change Mult (Dual (MonoidHom.id H) a.rep) a.rep ≠ 0
      rw [mult_dual_left_of_sign sign, mult_self a.irr a.pos]
      exact one_ne_zero

def trivialBlock (k H : Type) [Field k] [Group H] : Block k H :=
  ⟨1,one_pos,1,by
    intro U _
    by_cases hz : U = ⊥
    · exact Or.inl hz
    · right
      refine Submodule.eq_top_of_finrank_eq (le_antisymm U.finrank_le ?_)
      rw [Module.finrank_pi,Fintype.card_fin]
      exact Nat.one_le_iff_ne_zero.mpr (mt Submodule.finrank_eq_zero.mp hz)⟩

def trivialClass (k H : Type) [Field k] [IsAlgClosed k] [Group H] : Class k H :=
  cls (trivialBlock k H)

omit [CharZero k] in
theorem dual_trivial : dual (trivialClass k H) = trivialClass k H := by
  let a := trivialBlock k H
  have hs : Sign (MonoidHom.id H) 1 a.rep (1 : k) := by
    have one (g : H) : a.rep g = 1 := rfl
    refine ⟨1, isUnit_one, ?_, ?_⟩
    · intro g; rw [one,one,Matrix.transpose_one,Matrix.one_mul,Matrix.one_mul]
    · rw [one,Matrix.transpose_one,Matrix.one_mul,one_smul]
  apply Quotient.sound
  change Mult (Dual (MonoidHom.id H) a.rep) a.rep ≠ 0
  rw [mult_dual_left_of_sign hs, mult_self a.irr a.pos]
  exact one_ne_zero

/-- Concrete matrix parameter data; `Red` is the community polynomial
Zariski/unipotent-radical criterion, not a hypothesized block decomposition. -/
structure SOParam (k H : Type) [Field k] [Group H] (n : ℕ) where
  r : H →* Mat k (2*n+1)
  B : Mat k (2*n+1)
  unit : IsUnit B
  sym : Bᵀ = B
  inv : ∀ g, (r g)ᵀ * B * r g = B
  det : ∀ g, (r g).det = 1
  red : Red r

def SOParam.finiteCent (δ : SOParam k H n) :=
  {X : Mat k (2*n+1) | X ∈ IsomSet δ.r δ.B δ.B ∧ X.det = 1}.Finite

def SOParam.stdRep (δ : SOParam k H n) : Multiset (Class k H) :=
  standard δ.r (ss_of_red δ.r δ.red)

theorem SOParam.fields (δ : SOParam k H n) (hf : δ.finiteCent) :
    (∀ τ, δ.stdRep.count τ ≤ 1) ∧ (∀ τ ∈ δ.stdRep, dual τ = τ) :=
  standard_properties δ.r (ss_of_red δ.r δ.red) δ.B δ.unit δ.sym δ.inv hf

/-- Application to equation (6.20) in the branch with no trivial constituent. -/
theorem SOParam.levi_forced (δ : SOParam k H n) (hf : δ.finiteCent)
    (h0 : trivialClass k H ∉ δ.stdRep) (σ₀ : Multiset (Class k H))
    {l n' : ℕ} (hl : 1 ≤ l) (σ : Fin l → Multiset (Class k H))
    (hp : ∀ i, 1 ≤ (σ i).card)
    (hd : (∑ i, ((σ i).map degree).sum) + n' = n + 1)
    (he : (∑ i, (σ i + (σ i).map dual)) + σ₀ =
      δ.stdRep + (trivialClass k H ::ₘ {trivialClass k H})) :
    l = 1 ∧ (∀ i, σ i = {trivialClass k H}) ∧ n' = n ∧ σ₀ = δ.stdRep :=
  prop6_6_step6_levi_forced dual degree (trivialClass k H) dual_trivial rfl δ.stdRep σ₀
    h0 (δ.fields hf).1 (δ.fields hf).2 hl σ hp hd he

open Liuxiv.QuasiSplitReciprocityReduction

/-- Adapter for the two remaining analytic alternatives in Prop66Data.
For each input triple x, δ is interpreted as a matrix parameter over the
actual source group H. This does not construct either theta lift. -/
def withMatrixBlocks {SimpleTriple ParamSp Place GL1 Sp K : Type}
    [Group GL1] [Group Sp] [Zero K] (simpleType : SimpleTriple → SimpleQuasiSplitType)
    (rankOf : SimpleTriple → ℕ)
    (param : ∀ x, ParamSp → SOParam k H (rankOf x))
    (goodU : SimpleTriple → Set Place) (KSp : SimpleTriple → Place → Subgroup Sp)
    (VSp : SimpleTriple → ParamSp → Set (Sp → K))
    (first : ∀ x, (simpleType x).branch = .prop6_6 → ∀ δ : ParamSp,
      (param x δ).finiteCent → trivialClass k H ∈ (param x δ).stdRep →
      ∃ f : Sp → K, f ∈ VSp x δ ∧ f ≠ 0 ∧
        (∀ v ∈ goodU x, ∀ u ∈ KSp x v, ∀ g : Sp, f (g * u) = f g))
    (second : ∀ x, (simpleType x).branch = .prop6_6 → ∀ δ : ParamSp,
      (param x δ).finiteCent → trivialClass k H ∉ (param x δ).stdRep →
      ∃ (l n' : ℕ) (σ : Fin l → Multiset (Class k H)) (σ₀ : Multiset (Class k H)),
        1 ≤ l ∧ (∀ i, 1 ≤ (σ i).card) ∧
        (∑ i, ((σ i).map degree).sum) + n' = rankOf x + 1 ∧
        (∑ i, (σ i + (σ i).map dual)) + σ₀ =
          (param x δ).stdRep + (trivialClass k H ::ₘ {trivialClass k H}) ∧
        ((l = 1 ∧ (∀ i, σ i = {trivialClass k H}) ∧ n' = rankOf x ∧ σ₀ = (param x δ).stdRep) →
          ∃ fM : GL1 × Sp → K, fM ≠ 0 ∧
            (∀ v ∈ goodU x, ∀ u ∈ KSp x v, ∀ t g, fM (t, g * u) = fM (t, g)) ∧
            (∀ t : GL1, (fun g : Sp => fM (t, g)) ≠ 0 → (fun g : Sp => fM (t, g)) ∈ VSp x δ))) :
    Prop66Data (Place := Place) (ParamSp := ParamSp) (Irrep := Class k H)
      (GL1 := GL1) (Sp := Sp) (k := K) simpleType where
  hasFinCent x δ := (param x δ).finiteCent
  goodU := goodU
  KSp := KSp
  VSp := VSp
  dual := dual
  dim := degree
  triv := trivialClass k H
  dual_triv := dual_trivial
  dim_triv := rfl
  rankOf := rankOf
  stdRep x δ := (param x δ).stdRep
  stdRep_mult1 x δ hf := ((param x δ).fields hf).1
  stdRep_selfdual x δ hf := ((param x δ).fields hf).2
  case1_triv_mem := first
  case2_levi_and_descent := second

#print axioms withMatrixBlocks
#print axioms SOParam.fields
#print axioms SOParam.levi_forced
#print axioms orthogonal_finite
#print axioms standard_count
#print axioms standard_properties
end
end LiuSpBlocks
