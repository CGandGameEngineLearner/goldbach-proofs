import Conjectures.LanglandsBridges.Assembly.ProfiniteLift
noncomputable section
namespace DanusWeil.Places
open IntermediateField
variable (F : Type) [Field F] {Γ : Type} [LinearOrderedCommGroupWithZero Γ]
variable (v : Valuation (AlgebraicClosure F) Γ)
local notation "AutF" => Gal(AlgebraicClosure F/F)
def bounded : Subring (AlgebraicClosure F) where
  carrier := {x | ∀ g : AutF, v (g x) ≤ 1}
  one_mem' := fun g => by simp
  zero_mem' := fun g => by simp
  add_mem' := fun {x y} hx hy g => by rw [map_add];exact v.map_add_le (hx g) (hy g)
  neg_mem' := fun {x} hx g => by rw [map_neg,Valuation.map_neg];exact hx g
  mul_mem' := fun {x y} hx hy g => by rw [map_mul,map_mul];exact mul_le_one' (hx g) (hy g)

instance bAction : MulSemiringAction AutF (bounded F v) where
  smul g x := ⟨g x,fun h => x.property (h*g)⟩
  mul_smul _ _ _ := rfl
  one_smul _ := rfl
  smul_zero g := Subtype.ext (map_zero g)
  smul_add g x y := Subtype.ext (map_add g x.val y.val)
  smul_one g := Subtype.ext (map_one g)
  smul_mul g x y := Subtype.ext (map_mul g x.val y.val)

theorem bound (x : bounded F v) : v x.val ≤ 1 := x.property 1

def residueIdeal : Ideal (bounded F v) where
  carrier := {x | v x.val < 1}
  zero_mem' := by change v 0 < 1;simp
  add_mem' := fun {x y} hx hy => v.map_add_lt hx hy
  smul_mem' := by
    intro a b hb
    change v (a.val*b.val) < 1
    rw [map_mul]
    exact (mul_le_of_le_one_left' (bound F v a)).trans_lt hb

instance : (residueIdeal F v).IsPrime := by
  apply Ideal.isPrime_iff.mpr
  constructor
  · intro h
    have hh : (1 : bounded F v) ∈ residueIdeal F v := h.symm ▸ Submodule.mem_top
    exact (lt_irrefl (1:Γ)) (by simpa using (show v 1 < 1 from hh))
  · intro x y h
    by_contra! hh
    have hx := (bound F v x).eq_or_lt.resolve_right hh.1
    have hy := (bound F v y).eq_or_lt.resolve_right hh.2
    change v (x.val*y.val) < 1 at h
    rw [map_mul,hx,hy,one_mul] at h
    exact (lt_irrefl _) h

theorem bOpen (x : bounded F v) : IsOpen (MulAction.stabilizer AutF x : Set AutF) := by
  let K := adjoin F ({x.val} : Set (AlgebraicClosure F))
  have : FiniteDimensional F K := adjoin.finiteDimensional (Algebra.IsIntegral.isIntegral x.val)
  apply Subgroup.isOpen_of_mem_nhds _ (g := 1)
  apply Filter.mem_of_superset (K.fixingSubgroup_isOpen.mem_nhds (K.fixingSubgroup.one_mem))
  intro g hg
  exact Subtype.ext (hg ⟨x.val,mem_adjoin_simple_self F x.val⟩)

theorem bRoot (m : ℕ) (hm : 0 < m) (x : bounded F v) :
    ∃ y : bounded F v, y^m = x := by
  obtain ⟨y,hy⟩ := IsAlgClosed.exists_pow_nat_eq x.val hm
  refine ⟨⟨y,?_⟩,Subtype.ext hy⟩
  intro g
  apply (pow_le_one_iff_of_nonneg zero_le hm.ne').mp
  rw [← map_pow,← map_pow,hy]
  exact x.property g
theorem fix_residue (q : ℕ)
    (hq : ∀ x : F, v (algebraMap F _ x) ≤ 1 →
      v ((algebraMap F _ x)^q - algebraMap F _ x) < 1)
    (b : bounded F v) (hb : ∀ g : AutF, g • b = b) :
    b^q - b ∈ residueIdeal F v := by
  let E := AlgebraicClosure F
  let P := perfectClosure F E
  have : IsGalois P E := by rw [isGalois_iff];constructor <;> infer_instance
  have hp : b.val ∈ P := by
    obtain ⟨u,hu⟩ := (InfiniteGalois.mem_range_algebraMap_iff_fixed (k := ↥P)
      (K := E) b.val).mpr fun σ => congrArg Subtype.val (hb (σ.restrictScalars F))
    exact (show (u : E) = b.val from hu) ▸ u.property
  obtain ⟨n,y,hy⟩ := mem_perfectClosure_iff.mp hp
  have hle : v (algebraMap F _ y) ≤ 1 := by
    rw [hy,map_pow]
    exact pow_le_one₀ zero_le (bound F v b)
  have hh := hq y hle
  have : ExpChar E (ringExpChar F) :=
    expChar_of_injective_algebraMap (algebraMap F E).injective (ringExpChar F)
  rw [hy,pow_right_comm,← sub_pow_expChar_pow,map_pow] at hh
  change v (b.val ^ q - b.val) < 1
  exact lt_of_not_ge fun h => hh.not_ge (one_le_pow₀ h)

theorem bounded_lift (p n : ℕ) [Fact p.Prime] [CharP F p]
    (hq : ∀ x : F, v (algebraMap F _ x) ≤ 1 →
      v ((algebraMap F _ x)^(p^n) - algebraMap F _ x) < 1) :
    ∃ g : AutF, ∀ x : AlgebraicClosure F, (∀ h : AutF, v (h x) ≤ 1) →
      v (g x - x^(p^n)) < 1 := by
  let Q := residueIdeal F v
  have : CompactSpace AutF := absCompact F
  have : CharP (AlgebraicClosure F) p :=
    CharP.of_ringHom_of_ne_zero (algebraMap F _) p (Fact.out : p.Prime).ne_zero
  have : CharP (bounded F v) p := inferInstance
  have : CharP ((bounded F v) ⧸ Q) p :=
    CharP.of_ringHom_of_ne_zero (Ideal.Quotient.mk Q) p (Fact.out : p.Prime).ne_zero
  obtain ⟨g,hg⟩ := profinite_lift (G := AutF) Q p n (bOpen F v)
    (bRoot F v _ (pow_pos (Fact.out : p.Prime).pos n)) (fix_residue F v _ hq)
  exact ⟨g,fun x hx => hg ⟨x,hx⟩⟩
#print axioms bounded_lift
end DanusWeil.Places
