import Conjectures.LanglandsBridges.Assembly.Core.InducingSource
import Conjectures.LanglandsBridges.Assembly.Core.FromPair
import Conjectures.LanglandsBridges.Assembly.DualLevel

open LiuAssembly
namespace LiuSynthesis
variable {I A C M : Type} [AddCommGroup A] [Module ℂ A] [AddCommGroup C] [Module ℂ C]
  [Group M] {G : I → Type} [∀ i, Group (G i)] {K : ∀ i, Subgroup (G i)}
  [DecidableEq I] {U : Set I} {P : Subgroup (Adeles G K)}

theorem repsGood {v : U} {n : ℕ} {a : G v.val} {b : Fin n → G v.val}
    (hb : Reps (K v.val) a n b) :
    Reps (level G K U) (RestrictedProduct.mulSingle K v.val a) n
      (fun j => RestrictedProduct.mulSingle K v.val (b j)) := by
  classical
  let L (i : I) : Subgroup (G i) := if i ∈ U then K i else ⊥
  have hm (g : Adeles G K) : g ∈ level G K U ↔ ∀ i, g i ∈ L i := by
    constructor
    · intro hg i
      by_cases h : i ∈ U
      · simpa [L,h] using hg.1 i h
      · simp [L,h,hg.2 i h]
    · intro hg
      exact ⟨fun i h => by simpa [L,h] using hg i,fun i h => by simpa [L,h] using hg i⟩
  exact globalReps G K L _ hm v.val a b (by simpa [L,v.property] using hb)

theorem parabolicReps (pk : LocalPK G K P U) (v : U) {n : ℕ} (b : Fin n → G v.val) :
    ∃ p : Fin n → P, (∀ j i, i ∉ U → (p j).val i = 1) ∧
      ∀ j, (p j).val⁻¹ * RestrictedProduct.mulSingle K v.val (b j) ∈ level G K U := by
  choose r hr hk using fun j => pk v.val v.property (b j)
  refine ⟨fun j => ⟨_,hr j⟩,fun j i hi => ?_,fun j => ?_⟩
  · exact RestrictedProduct.mulSingle_eq_of_ne K _ (show i ≠ v.val by rintro rfl; exact hi v.property)
  · have he := fixedSingle G K U v _ (hk j)
    change (RestrictedProduct.mulSingleMonoidHom K v.val) _ ∈ _ at he
    rw [map_mul,map_inv] at he
    exact he

variable [∀ i, TopologicalSpace (G i)]
  {τ : Representation ℂ (Adeles G K) A} {m : P →* M} {σ : Representation ℂ M C}

theorem Inducing.eigen (D : Inducing τ P m σ) (pk : LocalPK G K P U)
    {f : A} (fix : ∀ a ∈ level G K U, τ a f = f)
    {n : ℕ} {a : Adeles G K} {b : Fin n → Adeles G K}
    (hb : Reps (level G K U) a n b)
    (p : Fin n → P) (supp : ∀ j i, i ∉ U → (p j).val i = 1)
    (part : ∀ j, (p j).val⁻¹ * b j ∈ level G K U)
    (val₀ : ℂ) (eig : ∀ u : C, (∀ r : P, r.val ∈ level G K U → σ (m r) u = u) →
      ∑ j, Complex.exp (D.height (p j)) • σ (m (p j)) u = val₀ • u)
    (hK : ∀ i, IsCompact (K i : Set (G i))) :
    ∑ j, τ (b j) f = val₀ • f := by
  have right (g k : Adeles G K) (hk : k ∈ level G K U) : D.ev f (g*k) = D.ev f g := by
    rw [← D.right,fix k hk]
  apply D.inj
  funext g
  rw [map_sum,Finset.sum_apply,map_smul,Pi.smul_apply]
  simp only [D.right]
  obtain ⟨r,c,k,rfl,hc⟩ := adelicPK G K P U pk g
  have inv (q : P) (hq : q.val ∈ level G K U) :
      σ (m q) (D.ev f c) = D.ev f c := by
    have he := D.left q f c
    have eq : q.val * c = c * q.val := by
      ext i
      by_cases hi : i ∈ U
      · simp [hc i hi]
      · simp [hq.2 i hi]
    rw [eq,right _ _ hq,zeroHeight P _ D.closed (compactGoodLevel G K hK U)
      D.height D.cont D.add q hq,Complex.exp_zero,one_smul] at he
    exact he.symm
  have shift := sum_unique _ (fun z => D.ev f (r.val*c*z))
    (fun t u hu => by rw [← mul_assoc,right _ _ hu]) (reps_left _ _ _ k.property hb) hb
  simp only [← mul_assoc] at shift
  rw [shift,right _ _ k.property,D.left]
  have term (j) : D.ev f (r.val*c*b j) = Complex.exp (D.height r) • σ (m r)
      (Complex.exp (D.height (p j)) • σ (m (p j)) (D.ev f c)) := by
    have comm : c * (p j).val = (p j).val * c := by
      ext i
      by_cases hi : i ∈ U
      · simp [hc i hi]
      · simp [supp j i hi]
    have e := right (r.val*c*(p j).val) _ (part j)
    rw [mul_assoc (r.val*c),mul_inv_cancel_left] at e
    rw [e,mul_assoc,comm,D.left,D.left]
  simp only [term]
  rw [← Finset.smul_sum,← map_sum,eig _ inv,map_smul,smul_comm]
end LiuSynthesis
#print axioms LiuSynthesis.Inducing.eigen
#print axioms LiuSynthesis.parabolicReps
#print axioms LiuSynthesis.repsGood
