import Conjectures.Langlands.GlobalEisensteinRationalityFeAndMaassSelbergV2.Transports
import Conjectures.Langlands.GlobalEisensteinRationalityFeAndMaassSelbergV2.Coordinates
import Mathlib.GroupTheory.GroupAction.Quotient
import Mathlib.SetTheory.Cardinal.Finite
import Mathlib.Tactic.Group
import Mathlib.Data.Set.Card
import Mathlib.Tactic.FieldSimp

/- Inlined from the local atk_lang_v2_p1W/Unfolding.lean. -/
/-!
Unfolding at arbitrary finite index, with stabilizers. Work on X = G/K.
The group Γ acts on X, H is the rational parabolic, and p indexes the
finite unipotent average. Each point of the average is counted with its
own multiplicity, even when several terms have the same image modulo Γ.
-/
namespace Unfold
open Function MulAction
open scoped Classical
noncomputable section

variable {Γ X J : Type} [Group Γ] [MulAction Γ X]

def split (H : Subgroup Γ) : ((Γ ⧸ H) × H) ≃ Γ :=
  Equiv.ofBijective (fun t => t.1.out * t.2.val) (by
    constructor
    · rintro ⟨u,a⟩ ⟨v,b⟩ h
      change u.out * a.val = v.out * b.val at h
      have q (w : Γ ⧸ H) (c : H) : QuotientGroup.mk (w.out*c.val) = w := by
        exact (QuotientGroup.eq.mpr (show w.out⁻¹ * (w.out*c.val) ∈ H by
          rw [inv_mul_cancel_left]; exact c.property)).symm.trans (QuotientGroup.out_eq' w)
      have e : u = v := (q u a).symm.trans ((congrArg QuotientGroup.mk h).trans (q v b))
      subst v
      exact Prod.ext rfl (Subtype.ext (mul_left_cancel h))
    · intro a
      let u : Γ ⧸ H := QuotientGroup.mk a
      have ha : u.out⁻¹ * a ∈ H := QuotientGroup.eq.mp (QuotientGroup.out_eq' u)
      exact ⟨(u,⟨_,ha⟩),mul_inv_cancel_left _ _⟩)

def mass (p : J → X) (x : X) (r : Γ) : ℂ :=
  ∑' j : J, if r⁻¹ • x = p j then 1 else 0

lemma coset_mass (H : Subgroup Γ) (p : J → X) (x : X) (u : Γ ⧸ H) (b : H) :
    mass p x (split H (u,b)) = mass p (u.out⁻¹ • x) b := by
  change mass p x (u.out * b.val) = _
  simp only [mass,mul_inv_rev,mul_smul]
  rfl

def transport (Γ : Type) [Group Γ] [MulAction Γ X] (x y : X) :=
  {r : Γ | r⁻¹ • x = y}

def transportEquiv (x : X) (y : X) (a : Γ) (ha : a • x = y) :
    (stabilizer Γ x) ≃ ↥(transport Γ x y) where
  toFun u := ⟨u.val * a⁻¹,by
    change (u.val * a⁻¹)⁻¹ • x = y
    rw [mul_inv_rev,inv_inv,mul_smul,show u.val⁻¹ • x = x from
      (mem_stabilizer_iff.mp ((stabilizer Γ x).inv_mem u.property)),ha]⟩
  invFun r := ⟨r.val * a,by
    apply mem_stabilizer_iff.mpr
    rw [mul_smul,ha]
    exact (congrArg (r.val • ·) (show r.val⁻¹ • x = y from r.property)).symm.trans (smul_inv_smul _ _)⟩
  left_inv u := Subtype.ext (inv_mul_cancel_right _ _)
  right_inv r := Subtype.ext (mul_inv_cancel_right _ _)

lemma transport_finite (x y : X) [Finite (stabilizer Γ x)] :
    (transport Γ x y).Finite := by
  by_cases h : y ∈ orbit Γ x
  · obtain ⟨a,ha⟩ := h
    exact Set.finite_coe_iff.mp (Finite.of_equiv _ (transportEquiv x y a ha))
  · exact Set.finite_empty.subset (fun r hr => False.elim (h ⟨r⁻¹,hr⟩))

lemma one_mass (x y : X) [Finite (stabilizer Γ x)] :
    HasSum (fun r : Γ => if r⁻¹ • x = y then (1 : ℂ) else 0)
      (if y ∈ orbit Γ x then (Nat.card (stabilizer Γ x) : ℂ) else 0) := by
  have hfin := transport_finite (Γ := Γ) x y
  have eq (r : Γ) : (r⁻¹ • x = y) ↔ r ∈ hfin.toFinset :=
    (hfin.mem_toFinset (a := r)).symm
  have hs : HasSum (fun r : Γ => if r⁻¹ • x = y then (1:ℂ) else 0)
      (∑ r ∈ hfin.toFinset, if r⁻¹ • x = y then (1:ℂ) else 0) := hasSum_sum_of_ne_finset_zero
    (f := fun r : Γ => if r⁻¹ • x = y then (1:ℂ) else 0) (s := hfin.toFinset)
    (fun r hr => ite_eq_right (mt (eq r).mp hr))
  convert hs using 1
  split
  next h =>
    obtain ⟨a,ha⟩ := h
    have c : Nat.card (stabilizer Γ x) = hfin.toFinset.card := by
      rw [Nat.card_congr (transportEquiv x y a ha),Nat.card_coe_set_eq]
      exact (Set.ncard_eq_toFinset_card _ hfin)
    rw [c]
    symm
    simpa using Finset.sum_congr (s₁ := hfin.toFinset) (s₂ := hfin.toFinset)
      (f := fun r => if r⁻¹ • x = y then (1:ℂ) else 0) (g := fun _ => (1:ℂ))
      rfl (fun r hr => ite_eq_left ((eq r).mpr hr))
  next h =>
    exact (Finset.sum_eq_zero fun r _ =>
      ite_eq_right (fun he => h ⟨r⁻¹,he⟩)).symm

def multiplicity (Γ : Type) [Group Γ] [MulAction Γ X] (p : J → X) (x : X) : ℂ :=
  ∑' r : Γ, mass p x r

theorem mass_sum [Finite J] (p : J → X) (x : X) [Finite (stabilizer Γ x)] :
    HasSum (mass p x : Γ → ℂ)
      ((Nat.card (stabilizer Γ x) : ℂ) * ∑' j : J, if p j ∈ orbit Γ x then 1 else 0) := by
  let := Fintype.ofFinite J
  have ht := hasSum_sum (s := Finset.univ) (fun j _ => one_mass (Γ := Γ) x (p j))
  unfold mass
  simp only [tsum_fintype,Finset.mul_sum,mul_ite,mul_one,mul_zero]
  exact ht

theorem fold [Finite J] (H : Subgroup Γ) (p : J → X) (x : X) [Finite (stabilizer Γ x)] :
    HasSum (fun u : Γ ⧸ H => multiplicity H p (u.out⁻¹ • x))
      ((Nat.card (stabilizer Γ x) : ℂ) * ∑' j : J, if p j ∈ orbit Γ x then 1 else 0) := by
  have ht := (split H).hasSum_iff.mpr (mass_sum (Γ := Γ) p x)
  have hs := ht.prod_fiberwise (fun u => (ht.summable.prod_factor u).hasSum)
  apply hs.congr_fun
  intro u
  unfold multiplicity
  exact tsum_congr fun b => (coset_mass H p x u b).symm

end
end Unfold

/- Inlined from the local atk_lang_v2_p1W/Adjunction.lean. -/
namespace Unfold
open Function MulAction GlobalEis
open scoped Classical ComplexConjugate
noncomputable section

variable {Γ X J : Type} [Group Γ] [MulAction Γ X]

def wt (Γ : Type) [Group Γ] [MulAction Γ X] (x : X) : ℂ :=
  (Nat.card (stabilizer Γ x) : ℂ)⁻¹

def theta (H : Subgroup Γ) (u : X → ℂ) (x : X) : ℂ :=
  ∑' i : Γ ⧸ H, u (i.out⁻¹ • x)

def integral (Γ : Type) [Group Γ] [MulAction Γ X] (a b : X → ℂ) :=
  ∑' q : orbitRel.Quotient Γ X, wt Γ q.out * a q.out * conj (b q.out)

lemma integrate_one (Γ : Type) [Group Γ] [MulAction Γ X] (y : X) {b : X → ℂ}
    (hb : ∀ r : Γ, ∀ x, b (r • x) = b x) :
    HasSum (fun q : orbitRel.Quotient Γ X =>
      (if y ∈ orbit Γ q.out then 1 else 0) * conj (b q.out)) (conj (b y)) := by
  let w : orbitRel.Quotient Γ X := Quotient.mk _ y
  have hw : w.out ∈ orbit Γ y := Quotient.exact (Quotient.out_eq w)
  have hy : y ∈ orbit Γ w.out := Quotient.exact (Quotient.out_eq w).symm
  obtain ⟨a,ha⟩ := hw
  have he : b w.out = b y := ha ▸ hb a y
  have hz : (if y ∈ orbit Γ w.out then (1:ℂ) else 0) * conj (b w.out) = conj (b y) := by
    rw [ite_eq_left hy,he,one_mul]
  refine hz ▸ ?_
  apply hasSum_single w
  intro q hq
  rw [ite_eq_right (fun h : y ∈ orbit Γ q.out => hq ((Quotient.out_eq q).symm.trans
    (Quotient.sound (show orbitRel Γ X y q.out from h)).symm)),zero_mul]

theorem integrate_mass [Finite J] (H : Subgroup Γ) (p : J → X)
    (hΓ : ∀ x : X, Finite (stabilizer Γ x)) {b : X → ℂ}
    (hb : ∀ r : Γ, ∀ x, b (r • x) = b x) :
    HasSum (fun q : orbitRel.Quotient Γ X =>
      wt Γ q.out * theta H (multiplicity H p) q.out * conj (b q.out))
      (∑' j : J, conj (b (p j))) := by
  let := Fintype.ofFinite J
  rw [tsum_fintype]
  apply (hasSum_sum (s := Finset.univ) (fun j _ => integrate_one Γ (p j) hb)).congr_fun
  intro q
  let := hΓ q.out
  have hn : (Nat.card (stabilizer Γ q.out) : ℂ) ≠ 0 := by exact_mod_cast Nat.card_pos.ne'
  rw [theta,(fold H p q.out).tsum_eq,wt,inv_mul_cancel_left₀ hn,tsum_fintype,Finset.sum_mul]

/-- A section represented by finitely many weighted unipotent fibers. -/
def Expansion (H : Subgroup Γ) {Z : Type} (J : Z → Type) (p : ∀ z, J z → X)
    (S : Finset Z) (c : Z → ℂ) (u : X → ℂ) :=
  ∀ x, u x = ∑ z ∈ S, c z * multiplicity H (p z) x

theorem integrate_expansion (H : Subgroup Γ) (hΓ : ∀ x : X, Finite (stabilizer Γ x))
    {Z : Type} {J : Z → Type} [∀ z, Finite (J z)] {p : ∀ z, J z → X}
    {S : Finset Z} {c : Z → ℂ} {u b : X → ℂ}
    (hu : Expansion H J p S c u) (hb : ∀ r : Γ, ∀ x, b (r • x) = b x) :
    HasSum (fun q : orbitRel.Quotient Γ X => wt Γ q.out * theta H u q.out * conj (b q.out))
      (∑ z ∈ S, c z * ∑' j, conj (b (p z j))) := by
  have e (x : X) : theta H u x = ∑ z ∈ S, c z * theta H (multiplicity H (p z)) x := by
    let := hΓ x
    apply HasSum.tsum_eq
    have h (z : Z) : HasSum (fun i : Γ ⧸ H => multiplicity H (p z) (i.out⁻¹ • x))
        (theta H (multiplicity H (p z)) x) := (fold H (p z) x).summable.hasSum
    exact (hasSum_sum (s := S) (fun z _ => (h z).mul_left (c z))).congr_fun (fun _ => hu _)
  apply (hasSum_sum (s := S) (fun z _ =>
    (integrate_mass H (p z) hΓ hb).mul_left (c z))).congr_fun
  intro q
  rw [e,Finset.mul_sum,Finset.sum_mul]
  apply Finset.sum_congr rfl
  intro z _
  ring

theorem unfolding (H : Subgroup Γ) (hΓ : ∀ x : X, Finite (stabilizer Γ x))
    {Z : Type} {J : Z → Type} [∀ z, Finite (J z)] [∀ z, Nonempty (J z)]
    {p : ∀ z, J z → X} {S : Finset Z} {c : Z → ℂ} {u b : X → ℂ}
    (hu : Expansion H J p S c u) (hb : ∀ r : Γ, ∀ x, b (r • x) = b x) :
    integral Γ (theta H u) b =
      ∑ z ∈ S, (c z * (Nat.card (J z) : ℂ)) * conj (mean (fun j => b (p z j))) := by
  rw [integral,(integrate_expansion H hΓ hu hb).tsum_eq]
  apply Finset.sum_congr rfl
  intro z _
  have hn : (Nat.card (J z) : ℂ) ≠ 0 := by exact_mod_cast Nat.card_pos.ne'
  rw [mean,map_mul,map_inv₀,map_natCast,Complex.conj_tsum]
  field_simp

theorem integral_symm (Γ : Type) [Group Γ] [MulAction Γ X] (a b : X → ℂ) :
    integral Γ a b = conj (integral Γ b a) := by
  rw [integral,integral,Complex.conj_tsum]
  apply tsum_congr
  intro q
  simp only [wt,map_mul,map_inv₀,map_natCast,starRingEnd_self_apply]
  ring

end
end Unfold

/- Inlined from the local atk_lang_v2_p1W/Fibres.lean. -/
/-! Multiplicity on the unipotent fibers is constant. -/
namespace Unfold
open Function MulAction
open scoped Classical
noncomputable section
variable {Γ N X J : Type} [Group Γ] [MulAction Γ X] [Group N] [MulAction N X]

theorem finite_stab (H : Subgroup Γ) (x : X) [Finite (stabilizer Γ x)] :
    Finite (stabilizer H x) := by
  let f : stabilizer H x → stabilizer Γ x := fun u => ⟨u.val.val,u.property⟩
  exact Finite.of_injective f fun u v he => Subtype.ext (Subtype.ext (congrArg (fun t : stabilizer Γ x => t.val) he))

theorem mult_formula (Γ : Type) [Group Γ] [MulAction Γ X] [Finite J]
    (p : J → X) (x : X) [Finite (stabilizer Γ x)] :
    multiplicity Γ p x = (Nat.card (stabilizer Γ x) : ℂ) *
      ∑' j : J, if p j ∈ orbit Γ x then (1:ℂ) else 0 := (mass_sum _ _).tsum_eq

theorem mult_pos (Γ : Type) [Group Γ] [MulAction Γ X] [Finite J]
    (p : J → X) (x : X) [Finite (stabilizer Γ x)] (j : J) (hj : p j ∈ orbit Γ x) :
    ∃ a : ℕ, 0 < a ∧ multiplicity Γ p x = a := by
  let := Fintype.ofFinite J
  let s := Finset.univ.filter (fun i => p i ∈ orbit Γ x)
  have hp : 0 < s.card := Finset.card_pos.mpr ⟨j,Finset.mem_filter.mpr ⟨Finset.mem_univ _,hj⟩⟩
  refine ⟨Nat.card (stabilizer Γ x) * s.card,Nat.mul_pos Nat.card_pos hp,?_⟩
  rw [mult_formula,tsum_fintype,Nat.cast_mul,← Finset.sum_filter]
  simp [s]

theorem mult_invariant (Γ : Type) [Group Γ] [MulAction Γ X] (p : J → X) (x : X) (a : Γ) :
    multiplicity Γ p (a • x) = multiplicity Γ p x := by
  unfold multiplicity
  rw [← (Equiv.mulLeft a).tsum_eq (mass p (a • x))]
  apply tsum_congr
  intro r
  change mass p (a • x) (a*r) = _
  simp only [mass,mul_inv_rev,mul_smul,inv_smul_smul]

theorem mult_fiber [Finite J] (Λ : Subgroup Γ) (p : J → X) (x : X)
    (h : ∀ x : X, Finite (stabilizer Γ x)) :
    HasSum (fun i : Γ ⧸ Λ => multiplicity Λ p (i.out⁻¹ • x)) (multiplicity Γ p x) := by
  let := h x
  rw [mult_formula Γ p x]
  exact fold Λ _ _

structure Slice (Λ : Subgroup Γ) (N : Type) [Group N] [MulAction N X]
    (p : J → X) (x : X) : Prop where
  commute : ∀ a : Λ, ∀ b : N, ∀ z : X, a • (b • z) = b • (a • z)
  sub : ∀ a : Λ, ∀ z : X, a • z ∈ orbit N z
  norm : ∀ r : Γ, ∀ b : N, ∃ c : N, ∀ z : X, r • (b • z) = c • (r • z)
  covers : ∀ y : X, y ∈ orbit N x ↔ ∃! j, p j ∈ orbit Λ y
  inside : ∀ j, p j ∈ orbit N x

namespace Slice
variable {Λ : Subgroup Γ} {p : J → X} {x : X} (S : Slice Λ N p x)
include S

theorem stab_eq (y : X) (a : N) :
    stabilizer Λ (a • y) = stabilizer Λ y := by
  ext b
  rw [mem_stabilizer_iff,mem_stabilizer_iff,S.commute]
  exact (MulAction.injective a).eq_iff

theorem inner [Finite J] (h : ∀ x : X, Finite (stabilizer Γ x)) (y : X) :
    multiplicity Λ p y = if y ∈ orbit N x then (Nat.card (stabilizer Λ y) : ℂ) else 0 := by
  let := h y
  let := finite_stab Λ y
  rw [mult_formula]
  split
  next hy =>
    obtain ⟨j,hj,hu⟩ := (S.covers y).mp hy
    rw [tsum_eq_single j,ite_eq_left hj,mul_one]
    intro k hn
    exact ite_eq_right (fun hk => hn (hu k hk))
  next hy =>
    have no (k : J) : p k ∉ orbit Λ y := by
      rintro ⟨a,ha⟩
      have he : y = a⁻¹ • p k := by rw [← ha,inv_smul_smul]
      apply hy
      rw [he]
      exact orbit_eq_iff.mpr (S.inside k) ▸ S.sub a⁻¹ (p k)
    simp [no]

theorem constant [Finite J] (h : ∀ x : X, Finite (stabilizer Γ x)) (y : X) (a : N) :
    multiplicity Γ p (a • y) = multiplicity Γ p y := by
  apply (mult_fiber Λ p _ h).unique
  apply (mult_fiber Λ p _ h).congr_fun
  intro i
  obtain ⟨b,hb⟩ := S.norm i.out⁻¹ a
  rw [hb,S.inner h,S.inner h,S.stab_eq]
  have sm (z : X) : b • z ∈ orbit N x ↔ z ∈ orbit N x := by
    constructor
    · rintro ⟨r,hr⟩
      exact ⟨b⁻¹ * r,by change (b⁻¹ * r) • x = z; rw [mul_smul,show r • x = b • z from hr,inv_smul_smul]⟩
    · rintro ⟨r,rfl⟩
      exact ⟨b*r,mul_smul b r x⟩
  simp only [sm]

theorem value [Finite J] (h : ∀ x : X, Finite (stabilizer Γ x)) (y : X) :
    multiplicity Γ p y = if ∃ r : Γ, r • y ∈ orbit N x then multiplicity Γ p x else 0 := by
  split
  next he =>
    obtain ⟨r,a,ha⟩ := he
    rw [← mult_invariant Γ p y r,← ha,S.constant h]
  next he =>
    let := h y
    rw [mult_formula]
    have no (k : J) : p k ∉ orbit Γ y := by
      rintro ⟨r,hr⟩
      exact he ⟨r,by rw [show r • y = p k from hr]; exact S.inside k⟩
    simp [no]

theorem positive [Finite J] (h : ∀ x : X, Finite (stabilizer Γ x)) :
    ∃ a : ℕ, 0 < a ∧ multiplicity Γ p x = a := by
  let := h x
  obtain ⟨j,⟨r,hr⟩,_⟩ := (S.covers x).mp (mem_orbit_self _)
  exact mult_pos Γ p x j ⟨r.val,hr⟩

end Slice
end
end Unfold

/- Inlined from the local atk_lang_v2_p1W/AverageOrbit.lean. -/
namespace Unfold
open MulAction
open scoped Classical
noncomputable section

variable {G : Type} [Group G] (Γ K P N : Subgroup G)

abbrev H := (P ⊓ Γ).subgroupOf Γ
abbrev U := N.comap (Γ.subtype.comp (H Γ P).subtype)

def level (g : G) := Γ.comap N.subtype ⊔ (K.map (MulAut.conj g).toMonoidHom).comap N.subtype
abbrev J (g : G) := N ⧸ level Γ K N g

def point (g : G) (i : J Γ K N g) : G ⧸ K := QuotientGroup.mk (i.out.val * g)
def base (g : G) : G ⧸ K := QuotientGroup.mk g

theorem level_stab (g : G) (u : N) :
    u ∈ (K.map (MulAut.conj g).toMonoidHom).comap N.subtype ↔
      u • base K g = base K g := by
  change (∃ k ∈ K, g*k*g⁻¹ = u.val) ↔
    (QuotientGroup.mk (u.val*g) : G ⧸ K) = QuotientGroup.mk g
  rw [eq_comm,QuotientGroup.eq]
  constructor
  · rintro ⟨k,hk,he⟩
    rw [← he]
    simpa using hk
  · intro h
    exact ⟨_,h,by group⟩

variable {Γ K P N}

theorem orbit_test (hp : N ≤ P) (hc : ∀ a b : N, a*b = b*a)
    (g : G) (i : J Γ K N g) (n : N) :
    point Γ K N g i ∈ orbit (U Γ P N) (n • base K g) ↔ QuotientGroup.mk n = i := by
  let L := (K.map (MulAut.conj g).toMonoidHom).comap N.subtype
  letI : L.Normal := ⟨fun a ha b => by rw [hc b a,mul_inv_cancel_right]; exact ha⟩
  have he : QuotientGroup.mk n = i ↔ n⁻¹ * i.out ∈ level Γ K N g := by
    exact ⟨fun e => QuotientGroup.eq.mp (e.trans (QuotientGroup.out_eq' i).symm),
      fun h => (QuotientGroup.eq.mpr h).trans (QuotientGroup.out_eq' i)⟩
  rw [he]
  change i.out • base K g ∈ orbit (U Γ P N) (n • base K g) ↔ n⁻¹ * i.out ∈ Γ.comap N.subtype ⊔ L
  rw [Subgroup.mem_sup_of_normal_right]
  constructor
  · rintro ⟨b,hb⟩
    let a : N := ⟨b.val.val.val,b.property⟩
    have h : (a*n) • base K g = i.out • base K g := by rw [mul_smul]; exact hb
    refine ⟨a,b.val.val.property,(a*n)⁻¹*i.out,?_,?_⟩
    · apply (level_stab K N _ _).mpr
      rw [mul_smul,← h,inv_smul_smul]
    · rw [hc a n]
      group
  · rintro ⟨a,ha,b,hb,he⟩
    let r : Γ := ⟨a.val,ha⟩
    let l : H Γ P := ⟨r,⟨hp a.property,ha⟩⟩
    let t : U Γ P N := ⟨l,a.property⟩
    refine ⟨t,?_⟩
    change a • (n • base K g) = i.out • base K g
    have h : i.out = n * (a*b) := by rw [he,mul_inv_cancel_left]
    rw [h,← mul_assoc,hc n a,mul_smul,(level_stab K N g b).mp hb,mul_smul]

theorem unipotent_slice (hp : N ≤ P) (hc : ∀ a b : N, a*b = b*a)
    (hn : ∀ r ∈ P, ∀ u ∈ N, r*u*r⁻¹ ∈ N) (g : G) :
    Slice (U Γ P N) N (point Γ K N g) (base K g) := by
  have sub (t : U Γ P N) (y : G ⧸ K) : t • y ∈ orbit N y :=
    ⟨⟨t.val.val.val,t.property⟩,rfl⟩
  refine ⟨?_,sub,?_,?_,fun j => ⟨j.out,rfl⟩⟩
  · intro a b z
    let c : N := ⟨a.val.val.val,a.property⟩
    change c • (b • z) = b • (c • z)
    rw [← mul_smul,hc,mul_smul]
  · intro r b
    let s := r.val.val
    refine ⟨⟨s*b.val*s⁻¹,hn _ r.property.1 _ b.property⟩,fun z => ?_⟩
    change s • (b.val • z) = (s * b.val * s⁻¹) • (s • z)
    rw [← mul_smul,← mul_smul,inv_mul_cancel_right]
  · intro y
    constructor
    · rintro ⟨n,rfl⟩
      exact ⟨QuotientGroup.mk n,(orbit_test hp hc g _ n).mpr rfl,fun j hj =>
        ((orbit_test hp hc g j n).mp hj).symm⟩
    · rintro ⟨j,⟨t,ht⟩,_⟩
      have he : y = t⁻¹ • (point Γ K N g j) := by
        rw [← show t • y = point Γ K N g j from ht,inv_smul_smul]
      have ho : point Γ K N g j ∈ orbit N (base K g) := ⟨j.out,rfl⟩
      rw [he]
      exact orbit_eq_iff.mpr ho ▸ sub t⁻¹ (point Γ K N g j)

end
end Unfold

/- Inlined from the local atk_lang_v2_p1W/Parabolic.lean. -/
namespace GlobalSeries
open Matrix AdelicHN
open scoped Matrix
noncomputable section
variable {A F : Type} [CommRing A] [Field F] {m n r : ℕ}

lemma radicals_commute (a b : radical A n r) : a*b = b*a := by
  apply Subtype.ext
  have ha := (le_of_eq radical_eq : radical A n r ≤ transGroup A n r) a.property
  have hb := (le_of_eq radical_eq : radical A n r ≤ transGroup A n r) b.property
  obtain ⟨X,hx,ea⟩ := ha
  obtain ⟨Y,hy,eb⟩ := hb
  simp only [Subgroup.coe_mul,ea,eb,trans_add]
  apply Units.ext
  exact congrArg (fun z : Mat n A => 1+z) (add_comm X Y)

lemma radical_para : radical A (m+m) m ≤ Para m A := by
  intro g hg
  simpa using (rows_eq (x := g*1) (y := 1) (rows_radical hg 1))

def parts (m : ℕ) (i : Fin (m+m)) : ℕ := if i.val < m then 0 else 1

lemma para_test {g : Big m A} : g ∈ Para m A ↔ g.val.BlockTriangular (parts m) := by
  constructor
  · intro h
    induction h using Subgroup.closure_induction with
    | mem g hg =>
      intro i j h
      unfold parts at h
      split_ifs at h <;> first | omega | exact hg i j (by omega) (by omega)
    | one =>
      intro i j h
      exact Matrix.one_apply_ne (fun he => by subst j; exact lt_irrefl _ h)
    | mul x y _ _ hx hy => exact hx.mul hy
    | inv x _ hx =>
      let := x.invertible
      rw [GeneralLinearGroup.coe_inv]
      exact blockTriangular_inv_of_blockTriangular hx
  · intro h
    apply Subgroup.subset_closure
    intro i j hi hj
    exact h (by simp [parts,hj,Nat.not_lt.mpr hi])

lemma para_split {g : Big m A} (hg : g ∈ Para m A) :
    ∃ (a b : H m A) (u : Big m A), u ∈ radical A (m+m) m ∧ g = pair a b * u := by
  obtain ⟨x,u,e,hx,hu,hv⟩ := GlobalEis.parabolic_factors _ (para_test.mp hg)
  have h : x ∈ Levi m A := by
    apply Subgroup.subset_closure
    intro i j h
    apply hx
    unfold parts
    split_ifs <;> omega
  obtain ⟨a,b,ex⟩ := levi_split h
  refine ⟨a,b,u,Subgroup.subset_closure ⟨hu,?_⟩,e.trans (congrArg (· * u) ex)⟩
  intro i j hij hn
  apply hv i j hij
  unfold parts
  split_ifs <;> omega

lemma radical_normal : ∀ g ∈ Para m A, ∀ u ∈ radical A (m+m) m, g*u*g⁻¹ ∈ radical A (m+m) m := by
  intro g hg u hu
  obtain ⟨a,b,v,hv,rfl⟩ := para_split hg
  rw [show pair a b * v * u * (pair a b * v)⁻¹ =
      pair a b * (v*u*v⁻¹) * (pair a b)⁻¹ by group]
  exact pair_conj _ _ (Subgroup.mul_mem _ (Subgroup.mul_mem _ hv hu) (Subgroup.inv_mem _ hv))

lemma rational_para [Nontrivial A] {φ : F →+* A} {g : Big m A}
    (hg : g ∈ Para m A ⊓ rationals φ (m+m)) :
    ∃ (a b : H m A) (u : Big m A), a ∈ rationals φ m ∧ b ∈ rationals φ m ∧
      u ∈ radical A (m+m) m ∧ g = pair a b * u := by
  obtain ⟨hp,X,rfl⟩ := hg
  have ht : X ∈ Para m F := by
    apply para_test.mpr
    intro i j h
    apply φ.injective
    rw [map_zero]
    exact (para_test.mp hp) h
  obtain ⟨a,b,u,hu,e⟩ := para_split ht
  rw [e,map_mul,map_pair]
  refine ⟨_,_,_,⟨a,rfl⟩,⟨b,rfl⟩,?_,rfl⟩
  obtain ⟨Y,hY⟩ := unipotent hu
  apply radical_mem (X := Y.map φ)
  change u.val.map φ = _
  rw [hY]
  ext i j
  rcases cases_fin i with ⟨i,rfl⟩ | ⟨i,rfl⟩ <;> rcases cases_fin j with ⟨j,rfl⟩ | ⟨j,rfl⟩ <;>
    simp only [Matrix.map_apply,bll,blh,bhl,bhh,Matrix.one_apply,apply_ite φ,map_zero,map_one,Matrix.zero_apply]

lemma para_invariance [Nontrivial A] {φ : F →+* A}
    {K : Subgroup (Big m A)} {f : Big m A → ℂ} (hf : SectionData φ K f)
    (g : Big m A) (hg : g ∈ Para m A ⊓ rationals φ (m+m)) (x : Big m A) :
    f (g*x) = f x := by
  obtain ⟨a,b,u,ha,hb,hu,rfl⟩ := rational_para hg
  rw [mul_assoc,hf.left _ ⟨pair_mem _ _,pair_rat ha hb⟩,hf.invN _ hu]

theorem middle_slice (Γ K : Subgroup (Big m A)) (g : Big m A) :
    Unfold.Slice (Unfold.U Γ (Para m A) (radical A (m+m) m)) (radical A (m+m) m)
      (Unfold.point Γ K (radical A (m+m) m) g) (Unfold.base K g) :=
  Unfold.unipotent_slice radical_para radicals_commute radical_normal g

end
end GlobalSeries

/- Inlined from the local atk_lang_v2_p1W/Cells.lean. -/
/-! Separate the contribution of each rational unipotent orbit.
The average is a finite sum over the exact quotient used in the statement. -/
namespace ConstantTerm
open Unfold MulAction GlobalEis
open scoped Classical
noncomputable section
variable {G : Type} [Group G] (Γ P N K : Subgroup G)

abbrev I := Γ ⧸ H Γ P
abbrev Class := orbitRel.Quotient (N.subgroupOf Γ) (I Γ P)
def tag (i : I Γ P) : Class Γ P N := Quotient.mk _ i
abbrev Fiber (c : Class Γ P N) := ↥(tag Γ P N ⁻¹' {c})
def atRep (f : G → ℂ) (x : G) (i : I Γ P) := f (i.out.val⁻¹ * x)
def eisen (f : G → ℂ) (x : G) := ∑' i, atRep Γ P f x i
def part (f : G → ℂ) (c : Class Γ P N) (x : G) :=
  ∑' i : Fiber Γ P N c, atRep Γ P f x i.val
def avgSum (f : G → ℂ) (g : G) :=
  ∑' j : J Γ K N g, f (j.out.val * g)
def ct (f : G → ℂ) (g : G) :=
  mean fun j : J Γ K N g => f (j.out.val * g)

variable {Γ P N K} {f : G → ℂ}

theorem atRep_mk (hf : ∀ p ∈ P ⊓ Γ, ∀ x, f (p*x) = f x)
    (r : Γ) (x : G) : atRep Γ P f x (QuotientGroup.mk r) = f (r.val⁻¹*x) := by
  let i : I Γ P := QuotientGroup.mk r
  have e : i.out⁻¹*r ∈ H Γ P := QuotientGroup.eq.mp (QuotientGroup.out_eq' i)
  have he := hf _ (show i.out.val⁻¹*r.val ∈ P ⊓ Γ from e) (r.val⁻¹*x)
  rwa [mul_assoc,mul_inv_cancel_left] at he

lemma move (hf : ∀ p ∈ P ⊓ Γ, ∀ x, f (p*x) = f x)
    (a : Γ) (x : G) (i : I Γ P) :
    atRep Γ P f (a.val*x) (a • i) = atRep Γ P f x i := by
  obtain ⟨r,rfl⟩ := QuotientGroup.mk_surjective i
  rw [Quotient.smul_mk,atRep_mk hf,atRep_mk hf]
  simp only [smul_eq_mul,Subgroup.coe_mul,mul_inv_rev,mul_assoc,inv_mul_cancel_left]

lemma eisen_left (hf : ∀ p ∈ P ⊓ Γ, ∀ x, f (p*x) = f x)
    (a : G) (ha : a ∈ Γ) (x : G) :
    eisen Γ P f (a*x) = eisen Γ P f x := by
  unfold eisen
  rw [← (toPerm (⟨a,ha⟩ : Γ)).tsum_eq (atRep Γ P f (a*x))]
  exact tsum_congr (move hf ⟨a,ha⟩ x)

lemma part_left (hf : ∀ p ∈ P ⊓ Γ, ∀ x, f (p*x) = f x)
    (c : Class Γ P N) (a : G) (ha : a ∈ Γ) (hn : a ∈ N) (x : G) :
    part Γ P N f c (a*x) = part Γ P N f c x := by
  let b : N.subgroupOf Γ := ⟨⟨a,ha⟩,hn⟩
  have eq (i : I Γ P) : tag Γ P N (b • i) = tag Γ P N i :=
    Quotient.sound (show orbitRel (N.subgroupOf Γ) _ (b • i) i from ⟨b,rfl⟩)
  let e : Fiber Γ P N c ≃ Fiber Γ P N c :=
    Equiv.subtypeEquiv (toPerm b : Equiv.Perm (I Γ P))
      (fun i => show tag Γ P N i = c ↔ tag Γ P N (b • i) = c by rw [eq])
  unfold part
  rw [← e.tsum_eq (fun i => atRep Γ P f (a*x) i.val)]
  exact tsum_congr (fun i => move hf b.val x i.val)

lemma part_right (hf : ∀ k ∈ K, ∀ x, f (x*k) = f x)
    (c : Class Γ P N) (k : G) (hk : k ∈ K) (x : G) :
    part Γ P N f c (x*k) = part Γ P N f c x := by
  apply tsum_congr
  intro i
  simp only [atRep,← mul_assoc,hf k hk]

theorem separate (hs : ∀ x, Summable (atRep Γ P f x)) (g : G) [Finite (J Γ K N g)] :
    HasSum (fun c => avgSum Γ N K (part Γ P N f c) g) (avgSum Γ N K (eisen Γ P f) g) := by
  let := Fintype.ofFinite (J Γ K N g)
  simp only [avgSum,tsum_fintype]
  exact hasSum_sum (s := Finset.univ) fun j _ =>
    ((hs (j.out.val*g)).hasSum.tsum_fiberwise (tag Γ P N))

lemma avg_rep (hc : ∀ a b : N, a*b = b*a)
    (hl : ∀ a ∈ Γ, a ∈ N → ∀ x, f (a*x) = f x)
    (hr : ∀ k ∈ K, ∀ x, f (x*k) = f x)
    (g : G) (s : N) (j : J Γ K N g) (he : QuotientGroup.mk s = j) :
    f (j.out.val*g) = f (s.val*g) := by
  let L := (K.map (MulAut.conj g).toMonoidHom).comap N.subtype
  let : L.Normal := ⟨fun a ha b => by rw [hc b a,mul_inv_cancel_right]; exact ha⟩
  have h : s⁻¹ * j.out ∈ Γ.comap N.subtype ⊔ L :=
    QuotientGroup.eq.mp (he.trans (QuotientGroup.out_eq' j).symm)
  obtain ⟨a,ha,b,⟨k,hk,eb⟩,eq⟩ := Subgroup.mem_sup_of_normal_right.mp h
  have e : j.out = a*s*b := by rw [hc a s,mul_assoc,eq,mul_inv_cancel_left]
  change g*k*g⁻¹ = b.val at eb
  rw [e,Subgroup.coe_mul,Subgroup.coe_mul,← eb,show a.val*s.val*(g*k*g⁻¹)*g = a.val*(s.val*g*k) by group,
    hl a.val ha a.property,hr _ hk]

lemma avg_shift (hc : ∀ a b : N, a*b = b*a)
    (hl : ∀ a ∈ Γ, a ∈ N → ∀ x, f (a*x) = f x)
    (hr : ∀ k ∈ K, ∀ x, f (x*k) = f x)
    (g : G) (t : N) :
    (∑' j : J Γ K N g, f (t.val * (j.out.val*g))) = avgSum Γ N K f g := by
  unfold avgSum
  rw [← (toPerm t : Equiv.Perm (J Γ K N g)).tsum_eq (fun j => f (j.out.val*g))]
  apply tsum_congr
  intro j
  rw [← mul_assoc]
  exact (avg_rep hc hl hr g (t*j.out) _ (congrArg (fun v : J Γ K N g => t • v) (QuotientGroup.out_eq' j))).symm

theorem zero_by_shifts (hc : ∀ a b : N, a*b = b*a)
    (hl : ∀ a ∈ Γ, a ∈ N → ∀ x, f (a*x) = f x)
    (hr : ∀ k ∈ K, ∀ x, f (x*k) = f x)
    (g : G) [Finite (J Γ K N g)] {T : Type} [Fintype T] [Nonempty T] (t : T → N)
    (hz : ∀ s : N, ∑ i, f ((t i).val * (s.val*g)) = 0) :
    avgSum Γ N K f g = 0 := by
  let := Fintype.ofFinite (J Γ K N g)
  have h : ∑ _i : T, avgSum Γ N K f g = 0 := by
    calc
      _ = ∑ i, ∑' j : J Γ K N g, f ((t i).val * (j.out.val*g)) :=
        Finset.sum_congr rfl fun i _ => (avg_shift hc hl hr g (t i)).symm
      _ = 0 := by simp only [tsum_fintype]; rw [Finset.sum_comm]; simp [hz]
  simpa [Fintype.card_ne_zero] using h

end
end ConstantTerm

/- Inlined from the local atk_lang_v2_p1W/Vanishing.lean. -/
namespace ConstantTerm
open Unfold MulAction GlobalEis
open scoped Classical
noncomputable section
variable {G : Type} [Group G] {Γ P N K U : Subgroup G} {f : G → ℂ}

def Meets (N U : Subgroup G) (d : G) := ∀ a ∈ U, d*a*d⁻¹ ∈ N

theorem level_conjugated (hc : ∀ a b : N, a*b = b*a) {d : G} (hd : Meets N U d)
    (b : N) (g : G) :
    level Γ K U (d⁻¹ * (b.val*g)) = level Γ K U (d⁻¹*g) := by
  unfold level
  congr 1
  ext t
  have test (x : G) :
      t ∈ (K.map (MulAut.conj x).toMonoidHom).comap U.subtype ↔ x⁻¹*t.val*x ∈ K := by
    change (∃ k ∈ K, x*k*x⁻¹ = t.val) ↔ _
    constructor
    · rintro ⟨k,hk,e⟩
      rw [← e]
      rwa [show x⁻¹ * (x * k * x⁻¹) * x = k by group]
    · intro h
      exact ⟨_,h,by group⟩
  rw [test,test]
  let y : N := ⟨_,hd t.val t.property⟩
  have e : b.val⁻¹ * (d*t.val*d⁻¹) * b.val = d*t.val*d⁻¹ :=
    congrArg Subtype.val (show b⁻¹*y*b = y by rw [hc b⁻¹ y,mul_assoc,inv_mul_cancel,mul_one])
  rw [show (d⁻¹*(b.val*g))⁻¹*t.val*(d⁻¹*(b.val*g)) =
    g⁻¹ * (b.val⁻¹ * (d*t.val*d⁻¹) * b.val) * g by group,e,
    show g⁻¹ * (d*t.val*d⁻¹) * g = (d⁻¹*g)⁻¹*t.val*(d⁻¹*g) by group]

lemma from_class {d : Γ} {c : Class Γ P N} (hd : tag Γ P N (QuotientGroup.mk d) = c)
    (i : Fiber Γ P N c) :
    ∃ b : N.subgroupOf Γ, i.val = QuotientGroup.mk (b.val*d) := by
  have he : tag Γ P N i.val = tag Γ P N (QuotientGroup.mk d) :=
    (show tag Γ P N i.val = c from i.property).trans hd.symm
  obtain ⟨b,hb⟩ := Quotient.exact he
  exact ⟨b,hb.symm⟩

set_option maxHeartbeats 600000 in
theorem vanish (hc : ∀ a b : N, a*b = b*a)
    (hl : ∀ p ∈ P ⊓ Γ, ∀ x, f (p*x) = f x)
    (hr : ∀ k ∈ K, ∀ x, f (x*k) = f x)
    (hs : ∀ x, Summable (atRep Γ P f x))
    {c : Class Γ P N} {d : Γ} (hd : tag Γ P N (QuotientGroup.mk d) = c)
    (h : Meets N U d.val) (hu : ∀ x, avgSum Γ U K f x = 0)
    (g : G) [Finite (J Γ K N g)] [Finite (J Γ K U (d.val⁻¹*g))] :
    avgSum Γ N K (part Γ P N f c) g = 0 := by
  let T := J Γ K U (d.val⁻¹*g)
  let := Fintype.ofFinite T
  let t : T → N := fun j => ⟨_,h j.out.val j.out.property⟩
  apply zero_by_shifts hc (part_left hl c) (part_right hr c) g t
  intro s
  let F := fun j : T => fun i : Fiber Γ P N c =>
    atRep Γ P f ((t j).val * (s.val*g)) i.val
  have hz (i : Fiber Γ P N c) : ∑ j : T, F j i = 0 := by
    obtain ⟨b,hb⟩ := from_class hd i
    let a : N := ⟨b.val.val,b.property⟩
    let r := a⁻¹ * s
    have he := hu (d.val⁻¹*(r.val*g))
    unfold avgSum J at he
    rw [level_conjugated hc h r g] at he
    change (∑' j : T, f (j.out.val * (d.val⁻¹*(r.val*g)))) = 0 at he
    rw [tsum_fintype] at he
    refine Eq.trans (Finset.sum_congr rfl (fun j _ => ?_)) he
    unfold F
    rw [hb,atRep_mk hl,Subgroup.coe_mul,mul_inv_rev]
    change f (d.val⁻¹ * a.val⁻¹ * ((t j).val * (s.val*g))) = _
    have comm : a.val⁻¹ * (t j).val = (t j).val * a.val⁻¹ :=
      congrArg Subtype.val (hc a⁻¹ (t j))
    rw [mul_assoc,← mul_assoc a.val⁻¹,comm]
    change f (d.val⁻¹ * (d.val * j.out.val * d.val⁻¹ * a.val⁻¹ * (s.val*g))) =
        f (j.out.val * (d.val⁻¹ * (a.val⁻¹ * s.val * g)))
    congr 1
    group
  have H (j : T) : HasSum (F j) (part Γ P N f c ((t j).val * (s.val*g))) :=
    ((hs _).subtype _).hasSum
  have hh := hasSum_sum (s := Finset.univ) (fun j _ => H j)
  exact hh.unique (hasSum_zero.congr_fun (fun i => hz i))

end
end ConstantTerm
