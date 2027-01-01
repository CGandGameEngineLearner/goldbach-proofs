import Conjectures.LanglandsBridges.V4SlAdjointFiniteObstructionLift.Forward
import Conjectures.LanglandsBridges.V4SlAdjointFiniteObstructionLift.Reverse
import Conjectures.LanglandsBridges.V4SlAdjointFiniteObstructionLift.Section

set_option maxHeartbeats 400000 in
theorem Conjectures.LanglandsBridges.V4SlAdjointFiniteObstructionLift : (by
  classical
  exact
    ∀ (l n : ℕ) [Fact l.Prime] (k Γ : Type) [NormedField k]
      [NormedAlgebra (Padic l) k] [Algebra.IsAlgebraic (Padic l) k] [IsAlgClosed k]
      [Group Γ] [TopologicalSpace Γ] [IsTopologicalGroup Γ]
      [CompactSpace Γ] [T2Space Γ] [TotallyDisconnectedSpace Γ],
    let I := Fin n
    let M := Matrix I I k
    let same := fun A B : M => ∃ z : kˣ, A = (z : k) • B
    let coeff := fun b : Γ → M => (∀ i j, Continuous (fun g => b g i j)) ∧
      ∃ L : Subalgebra (Padic l) k, FiniteDimensional (Padic l) L ∧ ∀ g i j, b g i j ∈ L
    ∀ (a : Γ → Mˣ) (L : Subalgebra (Padic l) k),
    let entry := fun (g : Γ) (i j u v : I) => (a g).val i u * ((a g)⁻¹).val v j
    2 ≤ n → FiniteDimensional (Padic l) L →
    (∀ g h, same (a (g*h)).val ((a g).val * (a h).val)) →
    (∀ i j u v, Continuous (fun g => entry g i j u v)) →
    (∀ g i j u v, entry g i j u v ∈ L) →
    ∃ (b : Γ → M) (z : Γ → Γ → kˣ) (N : Subgroup Γ),
      coeff b ∧ b 1 = 1 ∧ (∀ g, (b g).det = 1 ∧ same (b g) (a g).val) ∧
      (∀ g h, same (a g).val (a h).val → b g = b h) ∧
      N.Normal ∧ IsOpen (N : Set Γ) ∧ N.FiniteIndex ∧
      (∀ g h, b g * b h = (z g h : k) • b (g*h) ∧ z g h ^ n = 1) ∧
      (∀ g h t, z g h * z (g*h) t = z h t * z g (h*t)) ∧
      (∀ g h, ∀ x ∈ N, ∀ y ∈ N, z (g*x) (h*y) = z g h) ∧
      Iff (∃ r : Γ →* M, coeff r ∧ (∀ g, same (r g) (a g).val) ∧
        ∃ m : ℕ, 0 < m ∧ ∀ g, (r g).det ^ m = 1)
        (∃ (U : Subgroup Γ) (c : Γ → kˣ), U.Normal ∧ IsOpen (U : Set Γ) ∧
          U.FiniteIndex ∧ U ≤ N ∧ (∀ g, ∀ x ∈ U, c (g*x) = c g) ∧
          ∀ g h, z g h * c (g*h) = c g * c h)) := by
  classical
  intro l n _ k Γ _ _ _ _ _ _ _ _ _ _ I M same coeff a L entry hn hL hmul hcont hmem
  obtain ⟨b,hb,h1,hs,he⟩ := AL.sectionRep l n k Γ a L hn hL hmul hcont hmem
  have hd (g : Γ) : (b g).det = 1 := (hs g).1
  have ha (g : Γ) : PL.pcSame (b g) (a g).val := (hs g).2
  have hp (g h : Γ) : PL.pcSame (b (g*h)) (b g * b h) := by
    have e : PL.pcSame (a (g*h)).val ((a g).val * (a h).val) := hmul g h
    exact (ha _).trans (e.trans ((ha g).mul (ha h)).symm)
  have hn' : 0 < n := by omega
  have hb' : PL.pcCoeff l b := hb
  obtain ⟨z,hzc,hc,hpow,hz⟩ := PL.pcCocycle hn' b (continuous_matrix hb'.1) hd hp
  obtain ⟨N,hnorm,ho,hf,hinv⟩ := AL.pair z hzc
  refine ⟨b,z,N,hb,h1,hs,he,hnorm,ho,hf,fun g h => ⟨hz g h,hpow g h⟩,hc,hinv,?_⟩
  constructor
  · rintro ⟨r,hr,hra,m,hm,hdm⟩
    exact AL.forwardLift hn' a b z hb' hd ha hz N hnorm ho r hr hra m hm hdm
  · rintro ⟨U,c,_,hou,_,_,hcu,hcob⟩
    exact AL.reverseLift a b z hb' hd ha hz U c hou hcu hcob
