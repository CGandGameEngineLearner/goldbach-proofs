import Conjectures.ArxivProblems.HoweRigidTwo.Components

/-!
The late quotient has odd exponent, since a square root of one in its unit
group should map to one. The old quotient still uses the full exponent E.
-/

open Finset
open scoped Classical BigOperators
namespace RigidTwo.NeighbourClass
open NeighbourPhysical NeighbourTrial OldProjection OldQuotient OldPowerImage

def oddPart (E : ℕ) := E / 2 ^ E.factorization 2

theorem oddPart_pos {E : ℕ} (hE : 0 < E) : 0 < oddPart E :=
  Nat.ordCompl_pos 2 hE.ne'

theorem oddPart_le (E : ℕ) : oddPart E ≤ E := Nat.ordCompl_le _ 2

theorem oddPart_odd {E : ℕ} (hE : 0 < E) : Odd (oddPart E) :=
  Nat.coprime_two_right.mp (Nat.coprime_ordCompl Nat.prime_two hE.ne').symm

theorem dvd_oddPart {n E : ℕ} (hn : Odd n) (he : n ∣ E) : n ∣ oddPart E :=
  ((Nat.coprime_two_right.mpr hn).pow_right (E.factorization 2)).dvd_of_dvd_mul_left
    (by rw [oddPart,Nat.ordProj_mul_ordCompl_eq_self]; exact he)

variable {d Q R E : ℕ}

def dualProject (K : Subgroup (ZMod Q)ˣ) (E : ℕ) :
    V d Q R →* oldGroup (ZMod d)ˣ K E × lateGroup (ZMod R)ˣ (oddPart E) where
  toFun x := ((x.1, QuotientGroup.mk' (powerImage K E) x.2.1),
    QuotientGroup.mk' (powerImage (⊤ : Subgroup (ZMod R)ˣ) (oddPart E)) x.2.2)
  map_one' := by simp
  map_mul' x y := by simp

theorem dualProject_surj (K : Subgroup (ZMod Q)ˣ) (E : ℕ) :
    Function.Surjective (dualProject (d := d) (R := R) K E) := by
  rintro ⟨⟨a,b⟩,c⟩
  obtain ⟨u,rfl⟩ := QuotientGroup.mk'_surjective (powerImage K E) b
  obtain ⟨v,rfl⟩ := QuotientGroup.mk'_surjective
    (powerImage (⊤ : Subgroup (ZMod R)ˣ) (oddPart E)) c
  exact ⟨(a,u,v),rfl⟩

theorem project_involution (hE : 0 < E) (x : (ZMod R)ˣ) (hx : x ^ 2 = 1) :
    QuotientGroup.mk' (powerImage (⊤ : Subgroup (ZMod R)ˣ) (oddPart E)) x = 1 := by
  apply (quotient_powerImage_eq_one_iff _ _ _).mpr
  refine ⟨x,Subgroup.mem_top _,?_⟩
  obtain ⟨m,hm⟩ := oddPart_odd hE
  rw [hm,pow_succ,pow_mul,hx,one_pow,one_mul]

theorem separate (K : Subgroup (ZMod Q)ˣ) (χ : AddChar (Additive (V d Q R)) ℂ)
    (h : ∀ z ∈ K, χ (Additive.ofMul (labelIn d Q R z)) ^ E = 1) :
    ∃ μ : AddChar (Additive (oldGroup (ZMod d)ˣ K E)) ℂ,
      ∀ x : V d Q R, χ (Additive.ofMul x) =
        μ (Additive.ofMul (dualProject K E x).1) * pull (rough d Q R) χ (Additive.ofMul x.2.2) := by
  let ν := pull (labelIn d Q R) χ
  let π := QuotientGroup.mk' (powerImage K E)
  have hv (x : (ZMod Q)ˣ) (hx : π x = 1) : ν (Additive.ofMul x) = 1 := by
    obtain ⟨z,hz,rfl⟩ := (quotient_powerImage_eq_one_iff K E _).mp hx
    let g : (ZMod Q)ˣ →* ℂ := ν.toMonoidHom
    exact (map_pow g z E).trans (h z hz)
  obtain ⟨η,hη⟩ := exists_pull π (QuotientGroup.mk'_surjective _) ν hv
  let μ : AddChar (Additive (oldGroup (ZMod d)ˣ K E)) ℂ :=
    pull (MonoidHom.fst _ _) (pull (paidIn d Q R) χ) * pull (MonoidHom.snd _ _) η
  refine ⟨μ,fun x => ?_⟩
  rw [decompose χ]
  have hh : pull (labelIn d Q R) χ = pull π η := hη.symm
  rw [hh]
  rfl

theorem even_restriction [NeZero R] (K : Subgroup (ZMod Q)ˣ)
    (χ : AddChar (Additive (V d Q R)) ℂ)
    (μ : AddChar (Additive (oldGroup (ZMod d)ˣ K E)) ℂ)
    (hμ : ∀ x : V d Q R, χ (Additive.ofMul x) =
      μ (Additive.ofMul (dualProject K E x).1) * pull (rough d Q R) χ (Additive.ofMul x.2.2))
    (hker : ∃ x, dualProject K E x = 1 ∧ χ (Additive.ofMul x) ≠ 1)
    (hd : orderOf (pull (rough d Q R) χ) ∣ E) :
    Even (orderOf (pull (rough d Q R) χ)) := by
  obtain ⟨x,hx,hne⟩ := hker
  apply Nat.not_odd_iff_even.mp
  intro ho
  let ξ := pull (rough d Q R) χ
  have hh : ξ ^ oddPart E = 1 := orderOf_dvd_iff_pow_eq_one.mp (dvd_oddPart ho hd)
  have hv : QuotientGroup.mk' (powerImage (⊤ : Subgroup (ZMod R)ˣ) (oddPart E)) x.2.2 = 1 :=
    congrArg Prod.snd hx
  obtain ⟨z,_,hz⟩ := (quotient_powerImage_eq_one_iff _ _ _).mp hv
  have he : ξ (Additive.ofMul x.2.2) = 1 := by
    let g : (ZMod R)ˣ →* ℂ := ξ.toMonoidHom
    have hh' := DFunLike.congr_fun hh (Additive.ofMul z)
    rw [pow_apply,one_apply] at hh'
    rw [← hz]
    exact (map_pow g z _).trans hh'
  apply hne
  rw [hμ,hx,show pull (rough d Q R) χ (Additive.ofMul x.2.2) = 1 from he]
  simp

end RigidTwo.NeighbourClass
