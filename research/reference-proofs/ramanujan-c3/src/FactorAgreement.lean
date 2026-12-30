import GlobalRoots
namespace ResearchSupport.Defs.Ramanujan.C3
open Module GroupModel GRPoint WordComparison Conjectures.GeneralizedRamanujan
variable {F : Type} [Field F] {n m r : ℕ} {v : Ramanujan.Place F}
  {G : QuasiSplitModel F n} {B : MatrixFrame F m} {D : BasedDual G B r}
  {C : PinnedAction D} {p : PlaceLift v}
  {U V W : Type} [NormedAddCommGroup U] [InnerProductSpace ℂ U]
  [NormedAddCommGroup V] [InnerProductSpace ℂ V] [NormedAddCommGroup W] [InnerProductSpace ℂ W]
  {π : G.group.adelic →* End ℂ U}
  {σ : G.group.localPoints v →* End ℂ V} {τ : G.group.localPoints v →* End ℂ W}
  {P Q : LocalWD p.frame (localDual B p)} {T : WordCenter p B G}
  {legs legs' : LeviLegFamily C p} {o o' : NormalizedOrders F}
  (hπ : SmoothIrreducible π) (hs : LocalFactor G π v σ) (ht : LocalFactor G π v τ)
  (h1 : LeviWordLaws legs o T) (h2 : LeviWordLaws legs' o' T)
  (g1 : LocalInductionGraph legs o σ P) (g2 : LocalInductionGraph legs' o' τ Q)

include hπ hs ht h1 h2 g1 g2

theorem factor_words : jointValue (J := B.J) P.r = jointValue Q.r := by
  classical
  obtain ⟨f,hf,ef⟩ := factor_link G.group.level v hπ hs.1.1 ht.1.1 hs.2 ht.2
  obtain ⟨x,hx⟩ : ∃ x, f x ≠ 0 := by
    by_contra! h
    exact hf (LinearMap.ext h)
  funext i
  apply smul_left_injective ℂ hx
  have a := (T i).naturality (unitaryModule ht.1) (unitaryModule hs.1) f ef x
  exact (g1.word_test h1 hs.1 i (f x)).symm.trans (a.symm.trans
    ((congrArg f (g2.word_test h2 ht.1 i x)).trans (map_smul f _ _)))

theorem factor_parameters (op : P.openOrbit) (oq : Q.openOrbit) : Matches P Q := by
  have e := factor_words hπ hs ht h1 h2 g1 g2
  obtain ⟨g,hg,he⟩ := based_fixed_weil D P Q (fun b _ => congrFun e b)
  exact P.open_match Q op oq g hg he

theorem factor_agreement {k : Type} [Field k] [Finite k] [Algebra (RatFunc k) F] [FunctionField k F]
    {η : G.group.adelic →* ℂˣ} (d : DualDegreeData k D η)
    {ℓ : ℕ} [Fact ℓ.Prime] {ι : PadicAlgCl ℓ ≃+* ℂ}
    (s : GlobalLabel F ℓ ι B) (t : TameSystem p ℓ)
    (hp : ∀ R, WDRestriction s p t R → PureZero R) (op : P.openOrbit) (oq : Q.openOrbit) :
    FullDegreeAgreement d C p s t P ↔ FullDegreeAgreement d C p s t Q := by
  rw [← words_iff_full d C p s t P hp op,← words_iff_full d C p s t Q hp oq]
  unfold DegreeWords
  rw [factor_words hπ hs ht h1 h2 g1 g2]
