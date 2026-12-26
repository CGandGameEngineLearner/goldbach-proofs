import Conjectures.ArxivProblems.HoweRigidTwo.Rigid

/-! Lifting the auxiliary prime to the inverse of the prescribed
product on all three components. -/

open Finset
open scoped BigOperators Classical
namespace RigidTwo.NeighbourClass
open NeighbourProduct NeighbourFullNeighbours NeighbourTrial NeighbourPhysical
open OldPowerImage OldProjection OldQuotient

variable {d Q R E M t a : ℕ} {K : Subgroup (ZMod Q)ˣ}
    {B : Finset ℕ} {C : oldGroup (ZMod d)ˣ K E}

structure Eligible (B : Finset ℕ) (_t a R : ℕ) (K : Subgroup (ZMod Q)ˣ) (E : ℕ)
    (C : oldGroup (ZMod d)ˣ K E) : Prop where
  outside : a ∉ B
  prime : a.Prime ∧ 13 < a ∧ Residues a
  paid : (a : ZMod d) * (C.1 : ZMod d) = 1
  lift : ∃ z : (ZMod Q)ˣ, (a : ZMod Q) * (z : ZMod Q) = 1 ∧
    QuotientGroup.mk' (powerImage K E) z = C.2
  split : ∃ m j : ℕ, a ^ 2 - 1 = m*j*R ∧ m.Coprime j ∧ (m*j).Coprime R ∧
    m ∣ d ∧ j ∣ Q

variable [NeZero d] [NeZero Q] [NeZero R]

def Gap (B : Finset ℕ) (p q e : ℝ) (E R : ℕ) [NeZero R] (K : Subgroup (ZMod Q)ˣ)
    (d : ℕ) [NeZero d] : Prop :=
  let G := oldGroup (ZMod d)ˣ K E
  let H := lateGroup (ZMod R)ˣ (oddPart E)
  (∃ D : ℝ, 0 < D ∧ (B.card : ℝ) * (8*p*Fintype.card H) ≤ D / 4 ∧
    (oddPart E : ℝ) * D * (8*p*Fintype.card H) ≤ 1 / 4) ∧
  (Fintype.card (V d Q R) : ℝ) * ((1-q)^B.card + Real.exp (-(q*(1-q)*e)/2)) <
    (Fintype.card (G × H) : ℝ) *
      ((1 / (Fintype.card G : ℝ) / (Fintype.card H : ℝ) / 8) ^ oddPart E)

omit [NeZero d] [NeZero Q] [NeZero R] in
theorem Eligible.target (h : Eligible B t a R K E C) (hE : 0 < E) :
    ∃ y : V d Q R, dualProject K E y = (C,1) ∧
      (a : ZMod d) * (y.1 : ZMod d) = 1 ∧
      (a : ZMod Q) * (y.2.1 : ZMod Q) = 1 ∧
      (a : ZMod R) * (y.2.2 : ZMod R) = 1 := by
  obtain ⟨z,hz,hclass⟩ := h.lift
  obtain ⟨m,j,he,_⟩ := h.split
  have hh : a^2 ≡ 1 [MOD R] := by
    symm
    apply (Nat.modEq_iff_dvd' (Nat.one_le_pow _ _ h.prime.1.pos)).mpr
    rw [he]
    exact Nat.dvd_mul_left _ _
  have hsq : (a : ZMod R)*(a : ZMod R) = 1 := by
    simpa [sq] using (ZMod.natCast_eq_natCast_iff _ _ _).mpr hh
  let x : (ZMod R)ˣ := ⟨a,a,hsq,hsq⟩
  have hx : x^2 = 1 := by
    apply Units.ext
    rw [sq,Units.val_mul,Units.val_one]
    exact hsq
  refine ⟨(C.1,z,x),?_,h.paid,hz,hsq⟩
  change ((C.1,QuotientGroup.mk' (powerImage K E) z),
    QuotientGroup.mk' (powerImage (⊤ : Subgroup (ZMod R)ˣ) (oddPart E)) x) = _
  rw [hclass,project_involution hE x hx]

private theorem residue {m a P : ℕ} (x : (ZMod m)ˣ) (hx : (x : ZMod m) = P)
    (h : (a : ZMod m) * (x : ZMod m) = 1) : a * P ≡ 1 [MOD m] := by
  apply (ZMod.natCast_eq_natCast_iff _ _ _).mp
  rwa [Nat.cast_mul,← hx,Nat.cast_one]

set_option maxHeartbeats 450000 in
theorem class_or_mixed (B : Finset ℕ) (t : ℕ)
    (u : ℕ → (ZMod d)ˣ) (v : ℕ → (ZMod Q)ˣ) (K : Subgroup (ZMod Q)ˣ)
    (hu : ∀ i ∈ B, (u i : ZMod d) = i) (hv : ∀ i ∈ B, (v i : ZMod Q) = i)
    (hB : ∀ i ∈ B, i.Prime ∧ 13 < i ∧ Residues i)
    (hOld : ∀ i ∈ B, OldConditions i t d Q)
    (hd : 8 ∣ d) (p : ℝ) (hp : 0 < p) (hp1 : p ≤ 1/2)
    (E M : ℕ) (hE : 0 < E) (hm : ∀ j : ℕ, 0 < j → j ≤ M → j ∣ E)
    {q : ℝ} (heq : q = 1 - (1-p)^(oddPart E)) (hq : 0 < q) (hq1 : q < 1)
    (e : ℝ) (hsize : (E : ℝ)^2 * e ≤ B.card) (hpure : pure B u v K ((E : ℝ)^2 * e))
    (hlog : Real.log (Fintype.card (oldGroup (ZMod d)ˣ K E) : ℝ) < p * B.card / 10) :
    ∃ g : oldGroup (ZMod d)ˣ K E,
      (∃ J ⊆ B, Odd J.card ∧ (∏ i ∈ J, labels K E u v i) = g) ∧
      ∀ (a R : ℕ) [NeZero R] (r : ℕ → (ZMod R)ˣ),
        (∀ i ∈ B, (r i : ZMod R) = i) → Eligible B t a R K E (g^oddPart E) →
        Symbols.Clean B (labels K E u v) r → Gap B p q e E R K d →
        (∃ A ⊆ B, ProductWitness A {a} t d Q) ∨ mixed B u v r e M := by
  obtain ⟨g,hg,h⟩ := OddMoment.hit_or_near B p (labels K E u v) hp hp1 hlog
    (oddPart E) heq hq hq1
  refine ⟨g,hg,?_⟩
  intro a R _ r hr ha hclean hgap
  obtain ⟨y,hy,h₁,h₂,h₃⟩ := ha.target hE
  obtain ⟨⟨D,hD,hs,hx⟩,hgap'⟩ := hgap
  let w (i : ℕ) : V d Q R := (u i,v i,r i)
  rcases h (lateGroup (ZMod R)ˣ (oddPart E)) D hD hs hx (late_pow _) (V d Q R)
    (dualProject K E) (dualProject_surj K E) w y e (fun _ _ => rfl) hy hgap' with
    ⟨A,hA,hne,hprod⟩ | ⟨χ,hχ,hker⟩
  · obtain ⟨hd',hq',hr'⟩ := projections_of_hit w y
      (fun i hi => ⟨hu i (hA hi),hv i (hA hi),hr i (hA hi)⟩) hprod
    exact Or.inl ⟨A,hA,physical hne hA ha.outside ha.prime hB hd hOld ha.split
      (residue _ hd' h₁) (residue _ hq' h₂) (residue _ hr' h₃)⟩
  · have ho := character_order B u v r K hE hm hpure hsize hclean χ hχ hker
    refine Or.inr ⟨pull (paidIn d Q R) χ,pull (labelIn d Q R) χ,pull (rough d Q R) χ,?_,ho⟩
    simp only [w,decompose χ] at hχ
    exact hχ

end RigidTwo.NeighbourClass
