import Mathlib

/- Singleton-row rank limits from the actual ScoreDiagonal and register scale,
   openai/math@25d68c071b4859f800ddbe07a3d51f37830104d2:
   Bundle/ScoreDiagonal ff521f9a and Tape/Register/Construction f5e4f02e.
   The finite rank receiver uses actual Mathlib submodules, not an abstract
   stage or an assumed tape existence assertion. -/
noncomputable section
open Filter Topology
open scoped Classical
namespace DOT1.PortalSingleton

def normalized (x : ℕ→ℝ) (n : ℕ) : ℝ := x n / ((n:ℝ)+1)

private theorem index_exists (U : Ultrafilter ℕ) (hU : (U : Filter ℕ)≤atTop)
    (G : ℕ→ℕ→Prop) (hG : ∀ m,∀ᶠ n in (U : Filter ℕ),G n m) :
    ∃ d : ℕ→ℕ,Tendsto d (U : Filter ℕ) atTop ∧
      ∀ m,∀ᶠ n in (U : Filter ℕ),m≤d n ∧ G n (d n) := by
  classical
  let d (n : ℕ) : ℕ := Nat.findGreatest (G n) n
  have hStep (m : ℕ) : ∀ᶠ n in (U : Filter ℕ),m≤d n ∧ G n (d n) := by
    filter_upwards [(eventually_ge_atTop m).filter_mono hU,hG m] with n hn hg
    exact ⟨Nat.le_findGreatest hn hg,Nat.findGreatest_spec hn hg⟩
  exact ⟨d,tendsto_atTop.mpr (fun m=>(hStep m).mono fun _ hm=>hm.1),hStep⟩

private theorem selected_tendsto {K : Type*} {X : ℕ→Type*}
    (U : Ultrafilter ℕ) (F : ℕ→Finset K) (hF : Tendsto F atTop atTop)
    (f : K→∀ n,X n→ℝ) (r : K→ℝ) (P : ∀ n,X n→Prop)
    (x : ℕ→∀ n,X n) (e : ℕ→ℝ) (d : ℕ→ℕ)
    (hd : Tendsto d (U : Filter ℕ) atTop)
    (he : Tendsto (fun n=>e (d n)) (U : Filter ℕ) (𝓝 0))
    (hStep : ∀ᶠ n in (U : Filter ℕ),P n (x (d n) n) ∧
      ∀ k∈F (d n),dist (normalized (fun i=>f k i (x (d n) i)) n) (r k)<e (d n)) :
    ∃ y : ∀ n,X n,(∀ᶠ n in (U : Filter ℕ),P n (y n)) ∧
      ∀ k,Tendsto (normalized (fun i=>f k i (y i))) (U : Filter ℕ) (𝓝 (r k)) := by
  classical
  refine ⟨fun n=>x (d n) n,hStep.mono (fun _ hn=>hn.1),?_⟩
  intro k
  apply Metric.tendsto_nhds.mpr
  intro ε hε
  have hk : ∀ᶠ n in (U : Filter ℕ),k∈F (d n) :=
    ((hF.comp hd).eventually (eventually_ge_atTop ({k}:Finset K))).mono
      (fun _ hn=>hn (Finset.mem_singleton_self k))
  filter_upwards [hStep,hk,he.eventually_lt_const hε] with n hn hkn hsmall
  exact (hn.2 k hkn).trans hsmall

theorem diagonal {K : Type*} [Countable K] {X : ℕ→Type*}
    (U : Ultrafilter ℕ) (hU : (U : Filter ℕ)≤atTop)
    (f : K→∀ n,X n→ℝ) (r : K→ℝ) (P : ∀ n,X n→Prop)
    (h : ∀ (F : Finset K) (ε : ℝ),0<ε→∃ x : ∀ n,X n,
      (∀ᶠ n in (U : Filter ℕ),P n (x n)) ∧
      ∀ k∈F,∀ᶠ n in (U : Filter ℕ),dist (normalized (fun i=>f k i (x i)) n) (r k)<ε) :
    ∃ x : ∀ n,X n,(∀ᶠ n in (U : Filter ℕ),P n (x n)) ∧
      ∀ k,Tendsto (normalized (fun i=>f k i (x i))) (U : Filter ℕ) (𝓝 (r k)) := by
  classical
  obtain ⟨F,hF⟩ : ∃ F : ℕ→Finset K,Tendsto F atTop atTop := exists_seq_tendsto _
  let e (m : ℕ) : ℝ := 1/((m:ℝ)+1)
  choose x hx hxk using fun m=>h (F m) (e m) (by unfold e;positivity)
  let G (n m : ℕ) : Prop :=
    P n (x m n) ∧ ∀ k∈F m,dist (normalized (fun i=>f k i (x m i)) n) (r k)<e m
  have hG (m : ℕ) : ∀ᶠ n in (U : Filter ℕ),G n m :=
    (hx m).and ((F m).eventually_all.mpr (hxk m))
  obtain ⟨d,hd,hStep⟩ := index_exists U hU G hG
  have he : Tendsto (fun n=>e (d n)) (U : Filter ℕ) (𝓝 0) :=
    tendsto_one_div_add_atTop_nhds_zero_nat.comp hd
  exact selected_tendsto U F hF f r P x e d hd he
    ((hStep 0).mono (fun _ hn=>hn.2))

theorem ordinary_read (U : Ultrafilter ℕ) (hU : (U : Filter ℕ)≤atTop)
    (x : ℕ→ℝ) (r : ℝ)
    (h : Tendsto (normalized x) atTop (𝓝 r)) :
    Tendsto (normalized x) (U : Filter ℕ) (𝓝 r) :=
  h.mono_left hU

theorem total_read (U : Ultrafilter ℕ) :
    Tendsto (normalized fun n=>(n:ℝ)+1) (U : Filter ℕ) (𝓝 1) := by
  have h (n : ℕ) : normalized (fun k=>(k:ℝ)+1) n=1 := by
    unfold normalized
    exact div_self (by positivity)
  exact (tendsto_const_nhds : Tendsto (fun _ : ℕ=>(1:ℝ)) (U : Filter ℕ) (𝓝 1)).congr
    (fun n=>(h n).symm)

section Rank
variable (K : Type*) [Field K] (V : ℕ→Type*)
    [∀ n,AddCommGroup (V n)] [∀ n,Module K (V n)] [∀ n,Module.Finite K (V n)]

def rankRead (A : ∀ n,Submodule K (V n)) : ℕ→ℝ :=
  normalized (fun n=>Module.finrank K (A n))

theorem rank_valuation (U : Ultrafilter ℕ)
    (A B : ∀ n,Submodule K (V n)) (a b i s : ℝ)
    (ha : Tendsto (rankRead K V A) (U : Filter ℕ) (𝓝 a))
    (hb : Tendsto (rankRead K V B) (U : Filter ℕ) (𝓝 b))
    (hi : Tendsto (rankRead K V (fun n=>A n⊓B n)) (U : Filter ℕ) (𝓝 i))
    (hs : Tendsto (rankRead K V (fun n=>A n⊔B n)) (U : Filter ℕ) (𝓝 s)) :
    s+i=a+b := by
  have hv (n : ℕ) : rankRead K V (fun n=>A n⊔B n) n+
      rankRead K V (fun n=>A n⊓B n) n=rankRead K V A n+rankRead K V B n := by
    unfold rankRead normalized
    simp only [←add_div]
    congr 1
    exact_mod_cast Submodule.finrank_sup_add_finrank_inf_eq (A n) (B n)
  exact tendsto_nhds_unique ((hs.add hi).congr hv) (ha.add hb)

theorem rank_le (U : Ultrafilter ℕ) (A B : ∀ n,Submodule K (V n))
    (hAB : ∀ᶠ n in (U : Filter ℕ),A n≤B n) (a b : ℝ)
    (ha : Tendsto (rankRead K V A) (U : Filter ℕ) (𝓝 a))
    (hb : Tendsto (rankRead K V B) (U : Filter ℕ) (𝓝 b)) : a≤b := by
  apply le_of_tendsto_of_tendsto ha hb
  filter_upwards [hAB] with n hn
  unfold rankRead normalized
  have hnat : Module.finrank K (A n)≤Module.finrank K (B n) := Submodule.finrank_mono hn
  have hreal : (Module.finrank K (A n):ℝ)≤(Module.finrank K (B n):ℝ) := by exact_mod_cast hnat
  exact div_le_div_of_nonneg_right hreal (by positivity)

end Rank
end DOT1.PortalSingleton

