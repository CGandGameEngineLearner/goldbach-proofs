import Conjectures.LanglandsBridges.Assembly.LiuV4.ShiftLin
namespace LiuGlobalTransfer.Extension
open TMA EnvB
set_option maxHeartbeats 7000000
set_option maxRecDepth 9000
variable {F E I J K N : Type} [Field F] [Field E] [Fintype I] [DecidableEq I]
  [Fintype J] [DecidableEq J] [Fintype K] [DecidableEq K] [Fintype N] [DecidableEq N]
  [TopologicalSpace E] [T2Space E] [IsTopologicalDivisionRing E]
  {σ : G F →* Equiv.Perm I} {τ : G F →* Equiv.Perm K}
  {S : Set (MvPolynomial (ICv.Z I) ℤ)} {T : Set (MvPolynomial (ICv.Z K) ℤ)}
  {H : Subgroup (U I (B F))} {Q : Subgroup (U K (B F))}
  {b : J → M I (B F)} {c : N → M K (B F)}
  (e : B F →+* E)
theorem shiftOrbit {d : G F → U I (B F)}
    (hH : ∀ x, x ∈ H ↔ ICv.good S x) (hb : Frame H d σ b)
    (L : IntermediateField F (B F)) (hl : ∀ k i j, b k i j ∈ L)
    (x : U I E) (hx : ICv.good S x) (loc : x.val ∈ Loc d σ e) (i j : I) :
    (fun g : G F => (shift (σ g) (ICv.mp e (d g)) x).val i j) ∈ orbitSpan e L := by
  obtain ⟨u,hu,_⟩ := hb.unique hH e x hx
  rw [hu,hb.localLin] at loc
  simp_rw [shiftLin e hb.fix _ u x hu]
  exact linOrbit e L b hl u loc i j

theorem localOrbit (p : ℕ) [Fact p.Prime] [CharP F p] (ho : IsOpen (σ.ker : Set (G F)))
    (hH : ∀ x, x ∈ H ↔ ICv.good S x) (hQ : ∀ y, y ∈ Q ↔ ICv.good T y)
    (t : H ≃* Q) (f : Pol I K) (hf : ∀ x : H, applyP f x.val = ICv.coord (t x).val)
    (hs : ∀ (g : G F) (x : H), ∃ y : H, y.val = shift (σ g) 1 x.val ∧
      (t y).val = shift (τ g) 1 (t x).val)
    (d : G F → H) (hb : Frame H (fun g => (d g).val) σ b)
    (hc : Frame Q (fun g => (t (d g)).val) τ c)
    (x : U I E) (y : U K E) (hx : ICv.good S x) (hi : ICv.good S x⁻¹)
    (hy : ICv.good T y) (he : ICv.coord y = applyP f x)
    (lx : x.val ∈ Loc (fun g => (d g).val) σ e)
    (li : x.inv ∈ Loc (fun g => (d g).val) σ e) :
    y.val ∈ Loc (fun g => (t (d g)).val) τ e := by
  classical
  let D := Set.range (fun z : J × I × I => b z.1 z.2.1 z.2.2) ∪
    Set.range (fun z : N × K × K => c z.1 z.2.1 z.2.2)
  have hd : D ⊆ sc F := by
    rintro _ (⟨z,rfl⟩|⟨z,rfl⟩)
    · exact mem_separableClosure_iff.mpr ((hb.fix _).1 _ _)
    · exact mem_separableClosure_iff.mpr ((hc.fix _).1 _ _)
  obtain ⟨L,hL,hsep,hD,_⟩ := contain p ho D ((Set.finite_range _).union (Set.finite_range _)) hd
  have bl (k i j) : b k i j ∈ L := hD (Or.inl ⟨(k,i,j),rfl⟩)
  have cl (k i j) : c k i j ∈ L := hD (Or.inr ⟨(k,i,j),rfl⟩)
  obtain ⟨v,hv,_⟩ := hc.unique hQ e y hy
  rw [hv,hc.localLin]
  apply readGround e L hc.ind hc.fix cl v y hv
  intro i j
  have eq (g : G F) := shiftEval e hH t f hf (σ g) (τ g) (hs g) hx
    (ICv.go e ((hH _).mp (d g).property)) he (b := ICv.mp e (t (d g)).val) (by
      funext z
      unfold applyP
      rw [← ICv.evmap]
      change _ = e (applyP f (d g).val z)
      rw [hf]
      rcases z with ⟨s,k,l⟩
      cases s <;> rfl)
  simp_rw [← eq]
  apply polyOrbit e L (fun g => ICv.coord (shift (σ g) (ICv.mp e (d g).val) x)) _ (f (true,i,j))
  rintro ⟨s,k,l⟩
  cases s
  · have inv (g : G F) : (shift (σ g) (ICv.mp e (d g).val) x)⁻¹ =
        shift (σ g) (ICv.mp e (d g).val) x⁻¹ := by
      simp [shift,mul_assoc]
    change (fun g : G F => ((shift (σ g) (ICv.mp e (d g).val) x)⁻¹).val k l) ∈ _
    simp_rw [inv]
    exact shiftOrbit e hH hb L bl x⁻¹ hi li k l
  · exact shiftOrbit e hH hb L bl x hx lx k l
#print axioms localOrbit
end LiuGlobalTransfer.Extension
