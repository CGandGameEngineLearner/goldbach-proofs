import Conjectures.Langlands.GlobalEisensteinRationalityFeAndMaassSelbergV2.CoverGrid
import Conjectures.Langlands.GlobalEisensteinRationalityFeAndMaassSelbergV2.Integration

namespace Packet.Cuspidal
open GlobalEis GlobalSeries AdelicHN Function MulAction ConstantTerm
open scoped Classical ComplexConjugate
noncomputable section
variable {A F : Type} [CommRing A] [Field F] {m : ℕ} {φ : F →+* A}
  {K : Subgroup (Big m A)} {U : Bool → Submodule ℂ (Big m A → ℂ)}
  {h : Big m A → ℤ} {w : Big m A → ℂ} {tw : Family (Big m A)}

abbrev unip (φ : F →+* A) (m : ℕ) := Unfold.U (gamma φ m) (Para m A) (mid A m)

def stabEquiv (φ : F →+* A) (K : Subgroup (Big m A)) (g : Big m A) :
    stabilizer (unip φ m) (Unfold.base K g) ≃ ↥(Urat φ m ⊓ lattice K (mid A m) g) where
  toFun a := by
    let u : mid A m := ⟨a.val.val.val.val,a.val.property⟩
    exact ⟨u,a.val.val.val.property,(Unfold.level_stab K (mid A m) g u).mpr
      (mem_stabilizer_iff.mp a.property)⟩
  invFun u := by
    let a : gamma φ m := ⟨u.val.val,u.property.1⟩
    let b : par φ m := ⟨a,radical_para u.val.property,u.property.1⟩
    let v : unip φ m := ⟨b,u.val.property⟩
    exact ⟨v,mem_stabilizer_iff.mpr ((Unfold.level_stab K (mid A m) g u.val).mp u.property.2)⟩
  left_inv _ := rfl
  right_inv _ := rfl

def keeps (K : Subgroup (Big m A)) (a g : Big m A) :=
  a • Unfold.base K g ∈ orbit (mid A m) (Unfold.base K g)

lemma keeps_iff (K : Subgroup (Big m A)) (a g : Big m A) :
    keeps K a g ↔ ∃ n ∈ mid A m, ∃ k ∈ K, a*g = n*g*k := by
  constructor
  · rintro ⟨n,e⟩
    exact ⟨n.val,n.property,base_iff.mp e.symm⟩
  · rintro ⟨n,hn,e⟩
    exact ⟨⟨n,hn⟩,(base_iff.mpr e).symm⟩

lemma keeps_cancel {u : Big m A} (hu : u ∈ mid A m) (a g : Big m A) :
    keeps K (u*a) g ↔ keeps K a g := by
  rw [keeps_iff,keeps_iff]
  constructor
  · rintro ⟨n,hn,k,hk,e⟩
    refine ⟨_,Subgroup.mul_mem _ (Subgroup.inv_mem _ hu) hn,k,hk,?_⟩
    rw [show a*g = u⁻¹*(n*g*k) by rw [← e,mul_assoc,inv_mul_cancel_left]]
    group
  · rintro ⟨n,hn,k,hk,e⟩
    exact ⟨_,Subgroup.mul_mem _ hu hn,k,hk,by rw [mul_assoc,e]; group⟩

lemma keeps_central (K : Subgroup (Big m A)) (a b : H m A) (z t : Aˣ) (g : Big m A) :
    keeps K (pair a b) (pair (central m z) (central m t)*g) ↔ keeps K (pair a b) g := by
  let q := pair (central m z) (central m t)
  have hq : q ∈ Para m A := levi_le (pair_mem _ _)
  have comm : pair a b * q = q * pair a b := by
    unfold q
    rw [pair_mul,pair_mul,central_commute,central_commute t]
  change keeps K (pair a b) (q*g) ↔ _
  rw [keeps_iff,keeps_iff]
  constructor
  · rintro ⟨n,hn,k,hk,e⟩
    refine ⟨_,radical_normal _ (Subgroup.inv_mem _ hq) _ hn,k,hk,?_⟩
    rw [← mul_assoc,comm,mul_assoc] at e
    rw [show pair a b * g = q⁻¹ * (n * (q*g)*k) by rw [← e,inv_mul_cancel_left]]
    group
  · rintro ⟨n,hn,k,hk,e⟩
    refine ⟨_,radical_normal _ hq _ hn,k,hk,?_⟩
    rw [← mul_assoc,comm,mul_assoc,e]
    group

lemma keeps_balanced [Nontrivial A] (K : Subgroup (Big m A)) (a : par φ m)
    (z t : Aˣ) (g : Big m A) :
    keeps K a.val.val (pair (central m z) (central m t)*g) ↔ keeps K a.val.val g := by
  obtain ⟨b,c,u,_,_,hu,e⟩ := rational_para (show a.val.val ∈ Para m A ⊓ rationals φ (m+m) from a.property)
  have h : a.val.val = (pair b c * u * (pair b c)⁻¹) * pair b c := by rw [e]; group
  rw [h,keeps_cancel (pair_conj b c hu),keeps_cancel (pair_conj b c hu),keeps_central]

def count (φ : F →+* A) (K : Subgroup (Big m A)) (g : Big m A) : ℂ :=
  ∑' i : par φ m ⧸ unip φ m, if keeps K (i.out⁻¹).val.val g then 1 else 0

lemma count_const [Nontrivial A] (φ : F →+* A) (K : Subgroup (Big m A))
    (z t : Aˣ) (g : Big m A) :
    count φ K (pair (central m z) (central m t)*g) = count φ K g := by
  unfold count
  exact tsum_congr (fun i => if_congr (keeps_balanced K i.out⁻¹ z t g) rfl rfl)

lemma mult_eq (hp : proper φ K) (B : input φ K h w U tw) (g : Big m A) :
    mult φ K g = (Nat.card ↥(Urat φ m ⊓ lattice K (mid A m) g) : ℂ) * count φ K g := by
  let : Finite (fibre φ K g) := B.fin g
  have hst (x : Big m A ⧸ K) : Finite (stabilizer (par φ m) x) := by
    have := hp x
    exact Unfold.finite_stab _ _
  let x := Unfold.base K g
  have S := middle_slice (gamma φ m) K g
  rw [mult,← (Unfold.mult_fiber (unip φ m) (pnt φ K g) x hst).tsum_eq,count,
    ← Nat.card_congr (stabEquiv φ K g),← tsum_mul_left]
  apply tsum_congr
  intro i
  rw [S.inner hst]
  change (if i.out⁻¹ • x ∈ orbit (mid A m) x then _ else (0:ℂ)) =
    _ * (if i.out⁻¹ • x ∈ orbit (mid A m) x then (1:ℂ) else 0)
  split
  next he =>
    obtain ⟨n,e⟩ := he
    rw [mul_one,← e,S.stab_eq]
  next => rw [mul_zero]

lemma mass_eq (hp : proper φ K) (B : input φ K h w U tw) (g : Big m A) :
    mass φ K w g = ((‖w g‖ : ℂ) ^ 2 / massN φ K g) / count φ K g := by
  rw [mass,mult_eq hp B,massN,StripMeasure.density,← Complex.mul_conj']
  change w g / (_ * count φ K g) * (Nat.card (fibre φ K g) : ℂ) * conj (w g) =
    w g * conj (w g) / (_ / (Nat.card (fibre φ K g) : ℂ)) / count φ K g
  simp only [div_eq_mul_inv,mul_inv,inv_inv]
  ring

end
end Packet.Cuspidal