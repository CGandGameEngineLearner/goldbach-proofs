import Conjectures.LanglandsBridges.Assembly.LiuV4.FormOrbit
namespace LiuGlobalTransfer.Form
open TMA EnvB Extension
set_option maxHeartbeats 6000000
variable {F E I J N : Type} [Field F] [Field E] [Fintype I] [DecidableEq I]
  [Fintype J] [DecidableEq J] [Fintype N] [DecidableEq N]
  [TopologicalSpace E] [T2Space E] [IsTopologicalDivisionRing E]
  {σ : G F →* Equiv.Perm J} {d : G F → U J (B F)}
  {H : Subgroup (U I (B F))} {Q : Subgroup (U J (B F))} {c : N → M J (B F)}
  {S : Set (MvPolynomial (ICv.Z J) ℤ)}
theorem localIff (p : ℕ) [Fact p.Prime] [CharP F p] (ho : IsOpen (σ.ker : Set (G F)))
    (hH : ClosedModel H) (hQ : ClosedModel Q) (hq : ∀ x, x ∈ Q ↔ ICv.good S x)
    (hc : Frame Q d σ c) (t : H ≃* Q) (f : Code I J (B F)) (b : Code J I (B F))
    (hf : Realizes f t) (hb : Realizes b t.symm)
    (sf : SeparableCode F f) (sb : SeparableCode F b)
    (hs : ∀ g : G F, Lifts t g.toRingHom (σ g) (d g))
    (e : B F →+* E) (x : U I E) (y : U J E)
    (hx : Point e H x) (hy : Point e Q y)
    (gy : ICv.good S y) (gi : ICv.good S y⁻¹)
    (ef : ICv.coord y = run e f x) (eb : ICv.coord x = run e b y) :
    (∀ z, ICv.coord x z ∈ ground e) ↔ y.val ∈ Loc d σ e ∧ y.inv ∈ Loc d σ e := by
  obtain ⟨L,hL,sl,cl,fl,bl⟩ := common p ho hc f b sf sb
  constructor
  · intro gr
    have fw (u : U I E) (v : U J E) (hu : Point e H u) (gv : ICv.good S v)
        (ev : ICv.coord v = run e f u) (hg : ∀ z, ICv.coord u z ∈ ground e) :
        v.val ∈ Loc d σ e := by
      obtain ⟨w,hw,_⟩ := hc.unique hq e v gv
      rw [hw,hc.localLin]
      apply readGround e L hc.ind hc.fix cl w v hw
      intro i j
      have hh (g : G F) := shiftRun e hH t f hf g.toRingHom (σ g) (d g) (hs g) hu ev
      simp_rw [hh]
      exact evalOrbit e L (fun _ => ICv.coord u) (fun z => orbit_const e L _ (hg z))
        (f (true,i,j)) (fl _)
    have hxi : Point e H x⁻¹ := (group e hH).inv_mem (show x ∈ group e hH from hx)
    have evi : ICv.coord y⁻¹ = run e f x⁻¹ := by
      obtain ⟨t',a,_,_⟩ := continuousExtend e hH hQ t f b hf hb
      let z : group e hH := ⟨x,hx⟩
      have eq : (t' z).val = y := Units.ext (Matrix.ext fun i j =>
        congrFun ((a z).trans ef.symm) (true,i,j))
      have inv := a z⁻¹
      rw [map_inv,Subgroup.coe_inv,eq] at inv
      exact inv
    refine ⟨fw x y hx gy ef gr,fw x⁻¹ y⁻¹ hxi gi evi ?_⟩
    rintro ⟨s,i,j⟩
    cases s
    · exact gr (true,i,j)
    · exact gr (false,i,j)
  · rintro ⟨ly,li⟩ z
    apply orbit_ground e L
    have eq (g : G F) : ICv.coord x z =
        run (eg e g) b (shift (σ g) (ICv.mp e (d g)) y) z :=
      congrFun (eb.trans (reverseRun e hQ t b hb g.toRingHom (σ g) (d g) (hs g) hy).symm) z
    rw [funext eq]
    apply evalOrbit e L (fun g => ICv.coord (shift (σ g) (ICv.mp e (d g)) y)) _ (b z) (bl z)
    rintro ⟨s,i,j⟩
    cases s
    · have inv (g : G F) : (shift (σ g) (ICv.mp e (d g)) y)⁻¹ =
          shift (σ g) (ICv.mp e (d g)) y⁻¹ := by simp [shift,mul_assoc]
      change (fun g : G F => ((shift (σ g) (ICv.mp e (d g)) y)⁻¹).val i j) ∈ _
      simp_rw [inv]
      exact shiftOrbit e hq hc L cl y⁻¹ gi li i j
    · exact shiftOrbit e hq hc L cl y gy ly i j
#print axioms localIff
end LiuGlobalTransfer.Form
