module

public import Conjectures.EmberEdisonNumberTheory.AlpogeEffectiveRoth.P.Framework.ArakelovDegreeBounds.FiltrationHeights.SubBound
public import Conjectures.EmberEdisonNumberTheory.AlpogeEffectiveRoth.P.Framework.ArakelovDegreeBounds.FiltrationHeights.AppEqRel

@[expose] public section

open Filter Topology
noncomputable section
namespace ArithmeticProofFramework.BasisTensorProductTheory
open RealValuedLattice SubmoduleSystem FiniteMassSubmoduleSystem
universe u

section Lattice
variable {L L' : Type*} [Lattice L] [RealValuedLattice L] [Lattice L'] [RealValuedLattice L'] {P : L → L' → Prop}

theorem existsDenseOneDivPosOfNat (iso : ∀ {a a' b b'}, P a a' → P b b' → rankDistance a' b' = rankDistance a b)
    (dense : ∀ a, a ∈ isAlgClosedIsLocalRing {b | ∃ b', P b b'}) (a : L) : ∃ c : L', ∀ x x', P x x' → rankDistance c x' ≤ rankDistance a x := by
  choose b hb isOpenMemTarget using fun n : ℕ => dense a (1 / ((n : ℝ) + 1)) Nat.one_div_pos_of_nat
  choose b' hb' using hb
  have lim : Tendsto (fun n : ℕ => 1 / ((n : ℝ) + 1)) atTop (𝓝 0) := tendsto_one_div_add_atTop_nhds_zero_nat
  obtain ⟨c, hc⟩ := existsLimSig b' fun ε hε => by
    obtain ⟨k, hk⟩ := eventually_atTop.1 (lim.eventually_lt_const (half_pos hε))
    refine ⟨k, fun m hm n hn => ?_⟩
    rw [iso (hb' m) (hb' n)]
    linarith [relBound_4 (b m) a (b n), supCommInfCommEq (b m) a, isOpenMemTarget m, isOpenMemTarget n, hk m hm, hk n hn]
  refine ⟨c, fun x x' hx => ?_⟩
  have lim' := (hc.add lim).add_const (rankDistance a x)
  rw [add_zero, zero_add] at lim'
  refine ge_of_tendsto' lim' fun n => ?_
  linarith [iso (hb' n) hx, relBound_4 c (b' n) x', supCommInfCommEq c (b' n), relBound_4 (b n) a x, supCommInfCommEq (b n) a, isOpenMemTarget n]

theorem existsLatticeHom (val_eq : ∀ {a a'}, P a a' → val a' = val a)
    (sup : ∀ {a a' b b'}, P a a' → P b b' → P (a ⊔ b) (a' ⊔ b')) (dense : ∀ a, a ∈ isAlgClosedIsLocalRing {b | ∃ b', P b b'}) :
    ∃ f : LatticeHom L L', (∀ a a', P a a' → f a = a') ∧ ∀ a, val (f a) = val a := by
  have iso : ∀ {a a' b b'}, P a a' → P b b' → rankDistance a' b' = rankDistance a b := fun {a a' b b'} ha hb => by
    simp only [rankDistance]
    linarith [val_sup_add_val_inf a b, val_sup_add_val_inf a' b', val_eq ha, val_eq hb, val_eq (sup ha hb)]
  choose f hf using existsDenseOneDivPosOfNat iso dense
  have ext : ∀ a a', P a a' → f a = a' := fun a a' h =>
    aEqB_5 (le_antisymm ((hf a a a' h).trans_eq (valueEqZero_30 a)) (valueNonneg_8 _ _))
  have evalBoundInProof : ∀ a b, rankDistance (f a) (f b) ≤ rankDistance a b := fun a b => le_of_forall_pos_le_add fun ε hε => by
    obtain ⟨x, ⟨x', hx⟩, isOpenMemTarget⟩ := dense b (ε / 2) (half_pos hε)
    linarith [relBound_4 (f a) x' (f b), supCommInfCommEq x' (f b), hf a x x' hx, hf b x x' hx, relBound_4 a b x]
  have hvalImpl : ∀ a, val (f a) = val a := fun a => by
    refine sub_eq_zero.1 (abs_nonpos_iff.1 (le_of_forall_pos_le_add fun ε hε => ?_))
    obtain ⟨x, ⟨x', hx⟩, isOpenMemTarget⟩ := dense a (ε / 2) (half_pos hε)
    have h₁ := abs_le.1 (subBound (f a) x')
    have h₂ := abs_le.1 (subBound a x)
    rw [abs_le]
    constructor <;> linarith [hf a x x' hx, val_eq hx]
  have hsup : ∀ a b, f (a ⊔ b) = f a ⊔ f b := fun a b => by
    refine leAntisymmLeOfForallPosLeAddEq dense (f := fun a => f (a ⊔ b)) (g := fun a => f a ⊔ f b)
      (fun _ _ => (evalBoundInProof _ _).trans (relIdentityAddLeAddLe_2 ..)) (fun _ _ => (relIdentityAddLeAddLe_2 ..).trans (evalBoundInProof _ _)) ?_ a
    rintro a ⟨a', ha⟩
    simp only [sup_comm a, sup_comm (f a)]
    refine leAntisymmLeOfForallPosLeAddEq dense (f := fun b => f (b ⊔ a)) (g := fun b => f b ⊔ f a)
      (fun _ _ => (evalBoundInProof _ _).trans (relIdentityAddLeAddLe_2 ..)) (fun _ _ => (relIdentityAddLeAddLe_2 ..).trans (evalBoundInProof _ _)) ?_ b
    rintro b ⟨b', hb⟩
    rw [ext _ _ (sup hb ha), ext _ _ ha, ext _ _ hb]
  have mono : Monotone f := OrderHomClass.mono (⟨f, hsup⟩ : SupHom L L')
  refine ⟨⟨⟨f, hsup⟩, fun a b => aEqB_3 (mono.map_inf_le a b) ?_⟩, ext, hvalImpl⟩
  have h := val_sup_add_val_inf (f a) (f b)
  rw [← hsup, hvalImpl, hvalImpl, hvalImpl] at h
  change val (f a ⊓ f b) ≤ val (f (a ⊓ b))
  linarith [hvalImpl (a ⊓ b), val_sup_add_val_inf a b]
end Lattice

variable {R : Type} [CommRing R] {N N' : FiniteMassSubmoduleSystem.{u} R}

theorem comapSubmoduleEqSub_2 {ι κ : Type} [Fintype ι] [Fintype κ] (t : Matrix κ ι R) (B : N.Sub κ) :
    rank (B.comap t : N.Sub ι) = rank (⊤ : N.Sub ι) + rank B - rank ((⊤ : N.Sub ι).map t ⊔ B : N.Sub κ) := by
  have e := congrArg ENNReal.toReal (N.rel_map t ⊤ B)
  rw [relEqSub le_sup_right, relEqSub le_top] at e
  linarith

theorem appIdentity_31 {P : ∀ (ι : Type) [Fintype ι], N.Sub ι → N'.Sub ι → Prop}
    (relIdentity_11 : ∀ {ι} [Fintype ι] {A A'}, P ι A A' → rank A' = rank A) (top : ∀ ι [Fintype ι], P ι ⊤ ⊤)
    (sup : ∀ {ι} [Fintype ι] {A A' B B'}, P ι A A' → P ι B B' → P ι (A ⊔ B) (A' ⊔ B'))
    (map : ∀ {ι κ} [Fintype ι] [Fintype κ] (t : Matrix κ ι R) {A A'}, P ι A A' → P κ (A.map t) (A'.map t))
    (dense : ∀ ι [Fintype ι] (A : N.Sub ι), A ∈ isAlgClosedIsLocalRing {B | ∃ B', P ι B B'}) :
    ∃ χ : N.toSubmoduleSystem.Hom N'.toSubmoduleSystem, SubAppCondition χ ∧ ∀ ι [Fintype ι] A A', P ι A A' → χ.app ι A = A' := by
  choose f ext hlg using fun (ι : Type) [Fintype ι] =>
    existsLatticeHom (L := N.Sub ι) (L' := N'.Sub ι) (P := P ι) relIdentity_11 sup (dense ι)
  replace hlg : ∀ ι [Fintype ι] (A : N.Sub ι), rank (f ι A) = rank A := hlg
  have evalBoundInProof : ∀ ι [Fintype ι] (A B : N.Sub ι), rankDistance (f ι A) (f ι B) ≤ rankDistance A B := fun ι _ =>
    subBound_4 (OrderHomClass.mono (f ι)) (hlg ι)
  have hmapImpl : ∀ {ι κ} [Fintype ι] [Fintype κ] (t : Matrix κ ι R) (A : N.Sub ι),
      f κ (A.map t) = (f ι A).map t := fun {ι κ} _ _ t => by
    refine leAntisymmLeOfForallPosLeAddEq (L := N.Sub ι) (L' := N'.Sub κ) (dense ι) (fun A B => ?_) (fun A B => ?_) ?_
    · exact (evalBoundInProof κ (A.map t) (B.map t)).trans (subBound_7 t A B)
    · exact (subBound_7 t (f ι A) (f ι B)).trans (evalBoundInProof ι A B)
    · rintro A ⟨A', h⟩
      rw [ext κ _ _ (map t h), ext ι _ _ h]
  have htop : ∀ ι [Fintype ι], f ι ⊤ = ⊤ := fun ι _ => ext ι _ _ (top ι)
  have hbot : ∀ ι [Fintype ι], f ι ⊥ = ⊥ := fun ι _ => CompleteRankLattice.aEqBot ((hlg ι ⊥).trans FiniteMassSubmoduleSystem.rank_bot).le
  have hcomap : ∀ {ι κ} [Fintype ι] [Fintype κ] (t : Matrix κ ι R) (B : N.Sub κ),
      f ι (B.comap t) = (f κ B).comap t := fun {ι κ} _ _ t B => by
    refine aEqB_4 (Sub.comapSubmoduleIff.1 ?_) (le_of_eq ?_)
    · rw [← hmapImpl]
      exact OrderHomClass.mono (f κ) (Sub.comapSubmoduleLeB t B)
    · have e : f κ ((⊤ : N.Sub ι).map t ⊔ B) = (⊤ : N'.Sub ι).map t ⊔ f κ B := by
        rw [← htop, ← hmapImpl]
        exact SupHomClass.map_sup (f κ) _ B
      rw [comapSubmoduleEqSub_2, ← e, ← htop, hlg, hlg, hlg, hlg, comapSubmoduleEqSub_2]
  exact ⟨⟨fun ι _ => ⟨f ι, htop ι, hbot ι⟩, hmapImpl, hcomap⟩, hlg, ext⟩

end ArithmeticProofFramework.BasisTensorProductTheory
