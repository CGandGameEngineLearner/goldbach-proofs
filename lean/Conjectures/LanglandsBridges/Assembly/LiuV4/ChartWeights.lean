import Conjectures.LanglandsBridges.Assembly.LiuV4.UpperMap
namespace LiuGlobalTransfer.Extension
open ICv RadA
set_option maxHeartbeats 6000000
variable {I J L F E : Type} [Fintype I] [DecidableEq I] [Fintype J] [DecidableEq J] [Fintype L]
  [Field F] [Field E]
  {S : Set (MvPolynomial (Z I) ℤ)} {T : Set (MvPolynomial (Z J) ℤ)}
  {H : Subgroup (G I (TMA.B F))} {Q : Subgroup (G J (TMA.B F))}
def deg (w : I → L → ℤ) (b : L → ℤ) (i : I) := ∑ k, w i k * b k
def TorusMatch (w : I → L → ℤ) (v : J → L → ℤ) (e : H ≃* Q) :=
    ∀ s : L → (TMA.B F)ˣ, ∃ x : H,
      x.val.val = Matrix.diagonal (fun i => (∏ k, s k ^ w i k).val) ∧
      (e x).val.val = Matrix.diagonal (fun i => (∏ k, s k ^ v i k).val)

theorem matchDiag (w : I → L → ℤ) (v : J → L → ℤ) (e : H ≃* Q) (ht : TorusMatch w v e)
    (b : L → ℤ) : Matches e (deg w b) (deg v b) := by
  intro s
  have sum (a : L → ℤ) : (∏ i, s ^ a i) = s ^ ∑ i, a i := by
    classical
    generalize (Finset.univ : Finset L) = R
    induction R using Finset.induction_on with
    | empty => simp
    | insert i R hi ih => rw [Finset.prod_insert hi,Finset.sum_insert hi,ih,zpow_add]
  obtain ⟨x,hx,he⟩ := ht (fun k => s ^ b k)
  refine ⟨x,Units.ext ?_,Units.ext ?_⟩
  · rw [hx]
    simp only [diag,deg,sum,← zpow_mul,mul_comm]
  · rw [he]
    simp only [diag,deg,sum,← zpow_mul,mul_comm]

theorem matchOver (ι : TMA.B F →+* E) (hH : ∀ x, x ∈ H ↔ good S x)
    (e : H ≃* Q) (f : Pol I J) (hf : ∀ x : H, applyP f x.val = coord (e x).val)
    {A : Subgroup (G I E)} {D : Subgroup (G J E)} (hA : ∀ x, x ∈ A ↔ good S x)
    (t : A ≃* D) (ht : ∀ x, coord (t x).val = applyP f x.val)
    (w : I → ℤ) (v : J → ℤ) (hm : Matches e w v) : Matches t w v := by
  have h (s : (TMA.B F)ˣ) : good S (diag w s) ∧ applyP f (diag w s) = coord (diag v s) := by
    obtain ⟨x,hx,he⟩ := hm s
    rw [←hx,hf,←he]
    exact ⟨(hH _).mp x.property,rfl⟩
  intro s
  let x : A := ⟨diag w s,(hA _).mpr (diagGood ι w (fun z => (h z).1) s)⟩
  exact ⟨x,rfl,diagMap ι w v f (fun z => (h z).2) s _ (ht x)⟩

theorem chartWeights (ι : TMA.B F →+* E) (hH : ∀ x, x ∈ H ↔ good S x) (hQ : ∀ y, y ∈ Q ↔ good T y)
    (e : H ≃* Q) (f : Pol I J) (r : Pol J I)
    (hf : ∀ x : H, applyP f x.val = coord (e x).val)
    (hr : ∀ y : Q, applyP r y.val = coord (e.symm y).val)
    (w : I → L → ℤ) (v : J → L → ℤ) (hm : TorusMatch w v e)
    (x : G I E) (y : G J E) (hx : good S x) (hy : coord y = applyP f x)
    (h b : L → ℤ) (s : Eˣ) :
    ((∀ i j, deg w b i ≤ deg w b j → x.val i j = (1 : TMA.M I E) i j) ↔
      ∀ i j, deg v b i ≤ deg v b j → y.val i j = (1 : TMA.M J E) i j) ∧
    (upperAt (deg w h) (deg w b) s x ↔ upperAt (deg v h) (deg v b) s y) := by
  let := ι.toAlgebra
  have : Infinite E := Infinite.of_injective ι ι.injective
  obtain ⟨A,ha⟩ := groupE ι S H hH
  obtain ⟨D,hd⟩ := groupE ι T Q hQ
  obtain ⟨t,ht,ht',_⟩ := extend ι hH hQ e f r hf hr A D ha hd
  let z : A := ⟨x,(ha _).mpr hx⟩
  have eq : y = (t z).val := Units.ext (Matrix.ext fun i j => congrFun (hy.trans (ht z).symm) (true,i,j))
  rw [eq,←rad_iff,←rad_iff]
  have m (a) := matchOver ι hH e f hf ha t ht _ _ (matchDiag w v e hm a)
  exact ⟨depthEquiv _ _ t f r ht ht' (m b) z,upperEquiv _ _ _ _ t f r ht ht' (m h) (m b) s z⟩
#print axioms chartWeights
end LiuGlobalTransfer.Extension
