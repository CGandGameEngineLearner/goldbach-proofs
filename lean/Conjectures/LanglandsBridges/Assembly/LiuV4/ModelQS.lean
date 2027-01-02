import Conjectures.LanglandsBridges.Assembly.LiuV4.ChartQS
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

theorem modelQS (p : ℕ) [Fact p.Prime] [CharP F p] (ho : IsOpen (σ.ker : Set (G F)))
    (hoτ : IsOpen (τ.ker : Set (G F)))
    (hH : ∀ x, x ∈ H ↔ ICv.good S x) (hQ : ∀ y, y ∈ Q ↔ ICv.good T y)
    (t : H ≃* Q) (f : Pol I K) (hf : ∀ x : H, applyP f x.val = ICv.coord (t x).val)
    (r : Pol K I) (hrf : ∀ y : Q, applyP r y.val = ICv.coord (t.symm y).val)
    (hs : Permutes σ τ t)

    (st : stable H σ) (st' : stable Q τ)
    {d : G F → U I (B F)} {l : G F → U K (B F)}
    {j : U I E} {k : U K E} {A : Subgroup (U I E)} {D : Subgroup (U K E)}
    (hj : ICv.good S j) (hk : ICv.good T k)
    (ha : Chart e S d σ j A) (hd : Chart e T l τ k D)
    (u : A ≃* D)
    (hu : ∀ x, ICv.coord (u x).val = applyP f x.val)
    (hr : ∀ y, ICv.coord (u.symm y).val = applyP r y.val) :
    QS e S d σ j ↔ QS e T l τ k := by
  obtain ⟨b,hb⟩ := getFrame p ho hH st (d := splitD F I) (IsLocallyConstant.const _)
    (fun _ => H.one_mem) (splitS H σ) (splitM H σ)
  obtain ⟨c,hc⟩ := getFrame p hoτ hQ st' (d := splitD F K) (IsLocallyConstant.const _)
    (fun _ => Q.one_mem) (splitS Q τ) (splitM Q τ)
  have one : ICv.good S (1 : U I E) := by simpa using ICv.go e ((hH _).mp H.one_mem)
  obtain ⟨A',ha'⟩ := chartExists e hH (splitD F I) σ 1
  have ht : (fun _ : G F => (t 1).val) = splitD F K := by rw [map_one];rfl
  obtain ⟨y,D',_,he,hd',v,_,_,hv,hw,_⟩ := chartTransfer e p ho hoτ hH hQ t f hf r hrf hs
    (fun _ => 1) hb (by rw [ht];exact hc : Frame Q _ τ c) 1 one A' ha'
  have eq : y = 1 := by
    apply Units.ext
    ext i j
    have m := congrFun he (true,i,j)
    have z := congrFun (hf 1) (true,i,j)
    rw [map_one] at z
    have hz := congrArg e z
    change e (ICv.ev (1 : U I (B F)) (f (true,i,j))) = e ((1 : M K (B F)) i j) at hz
    rw [ICv.evmap,map_one,Matrix.one_apply,apply_ite e,map_one,map_zero] at hz
    exact m.trans (hz.trans Matrix.one_apply.symm)
  rw [ht,eq] at hd'
  exact qsTransfer e hj hk ha ha' hd hd' u v f r hu hv hr hw
#print axioms modelQS
end LiuGlobalTransfer.Extension
