import Mathlib
import Conjectures.SunTwentyFour.LowDenominatorPruningAndShellAssembly.Periods

noncomputable section
open Function Finset Polynomial
namespace SunLow
open scoped Classical
variable {p : ℕ} [Fact p.Prime]
abbrev Clo (p : ℕ) [Fact p.Prime] := AlgebraicClosure (ZMod p)

lemma fixed_image {E : Type} [Field E] [Fintype E] [Algebra (ZMod p) E]
    (e : E →ₐ[ZMod p] Clo p) (a : Clo p) (ha : a^Fintype.card E = a) :
    ∃ x, e x = a := by
  let Q : Polynomial (Clo p) := X^Fintype.card E - X
  have hc : 1 < Fintype.card E := Fintype.one_lt_card
  have hd : Q.natDegree = Fintype.card E :=
    (natDegree_sub_eq_left_of_natDegree_lt
      (by rw [natDegree_X,natDegree_X_pow];exact hc)).trans (natDegree_X_pow _)
  have hn : Q ≠ 0 := by intro h;rw [h,natDegree_zero] at hd;omega
  have he : univ.image e = Q.roots.toFinset := by
    refine eq_of_subset_of_card_le ?_ ?_
    · intro x hx
      obtain ⟨y,_,rfl⟩ := mem_image.mp hx
      rw [Multiset.mem_toFinset,mem_roots hn,IsRoot.def]
      simp only [Q,eval_sub,eval_pow,eval_X,← map_pow,FiniteField.pow_card,sub_self]
    · rw [card_image_of_injective _ (show Function.Injective (fun x => e x) from e.injective),card_univ]
      exact Q.roots.toFinset_card_le.trans ((card_roots' Q).trans hd.le)
  have hx : a ∈ univ.image e := by
    rw [he,Multiset.mem_toFinset,mem_roots hn,IsRoot.def]
    simp [Q,ha]
  simpa using hx

def valid (g : Polynomial (ZMod p)) (n : ZMod p) (x : Clo p × Clo p) :=
  x.2 ≠ 0 ∧ (g.map (algebraMap (ZMod p) (Clo p))).eval x.1 =
      algebraMap (ZMod p) (Clo p) n * x.2^4 ∧
    ∃ d : ℕ, 0 < d ∧ x.1^(p^d) = x.1 ∧ x.2^(p^d) = x.2

abbrev Point (g : Polynomial (ZMod p)) (n : ZMod p) := {x // valid g n x}
variable {g : Polynomial (ZMod p)} {n : ZMod p}

def step (x : Point g n) : Point g n := by
  refine ⟨(x.val.1^p,x.val.2^p),pow_ne_zero _ x.property.1,?_,?_⟩
  · let φ := algebraMap (ZMod p) (Clo p)
    let F := frobenius (Clo p) p
    have hφ (c : ZMod p) : F (φ c) = φ c := by
      change (φ c)^p = _
      rw [← map_pow,ZMod.pow_card]
    have he : (g.map φ).map F = g.map φ := by
      rw [Polynomial.map_map, show F.comp φ = φ by ext t;exact hφ t]
    have h := congrArg F x.property.2.1
    change F ((g.map φ).eval x.val.1) = F (φ n * x.val.2^4) at h
    rw [← eval_map_apply,he,map_mul,hφ,map_pow] at h
    exact h
  · obtain ⟨d,hd,hx,hy⟩ := x.property.2.2
    refine ⟨d,hd,?_,?_⟩
    · dsimp;rw [← pow_mul,mul_comm,pow_mul,hx]
    · dsimp;rw [← pow_mul,mul_comm,pow_mul,hy]

lemma step_pow (x : Point g n) (d : ℕ) :
    (step^[d] x).val = (x.val.1^(p^d),x.val.2^(p^d)) := by
  induction d with
  | zero => simp
  | succ d ih =>
    rw [iterate_succ_apply',pow_succ,pow_mul,pow_mul]
    change ((step^[d] x).val.1^p,(step^[d] x).val.2^p) = _
    rw [ih]

lemma periodic (x : Point g n) : x ∈ periodicPts step := by
  obtain ⟨d,hd,h1,h2⟩ := x.property.2.2
  exact mk_mem_periodicPts hd (Subtype.ext ((step_pow x d).trans (Prod.ext h1 h2)))

lemma fixedFinite (g : Polynomial (ZMod p)) (n : ZMod p) (d : ℕ) (hd : 0 < d) :
    {x : Point g n | IsPeriodicPt step d x}.Finite := by
  let E := GaloisField p d
  let _ : Fintype E := Fintype.ofFinite E
  let e : E →ₐ[ZMod p] Clo p := IsAlgClosed.lift
  have hc : Fintype.card E = p^d := by
    rw [← Nat.card_eq_fintype_card]
    exact GaloisField.card p d hd.ne'
  let S := Set.range (fun a : E × E => (e a.1,e a.2))
  have hf : S.Finite := Set.finite_range _
  refine (hf.preimage (f:=fun x : Point g n => x.val) Subtype.val_injective.injOn).subset ?_
  intro x hx
  have h : step^[d] x = x := hx
  have he := step_pow x d
  rw [h,← hc] at he
  obtain ⟨a,ha⟩ := fixed_image e _ (congrArg Prod.fst he.symm)
  obtain ⟨b,hb⟩ := fixed_image e _ (congrArg Prod.snd he.symm)
  exact ⟨(a,b),Prod.ext ha hb⟩

def orbitModel (g : Polynomial (ZMod p)) (n : ZMod p) : OrbitData (Point g n) :=
  fromPeriods step periodic (fixedFinite g n)

end SunLow
