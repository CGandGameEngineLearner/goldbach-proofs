import Conjectures.EdgePublic.TothConditionalHistoryPath.KStep

namespace Path765
open RefreshPath
open TothMixing (d1)
noncomputable section

def rp (a p : ℝ) (F : List Y → ℝ) : ℕ → List Y → Y → ℝ
  | 0, w, x => F (w ++ [scl a x])
  | n+1, w, x => op p (rp a p F n (w ++ [scl a x])) x

lemma rp_bound {a p : ℝ} (hp : 0 ≤ p) (hp' : p ≤ 1)
    {F : List Y → ℝ} (hf : observable F) (n : ℕ) (w : List Y) (x : Y)
    (hx : State x) : |rp a p F n w x| ≤ 1 := by
  induction n generalizing w x with
  | zero => exact hf.1 _
  | succ n ih =>
    rw [rp,op]
    exact Usha411.prefixMix hp hp' (ih _ x hx) (TothMixing.K_bound_state (ih _) hx)

lemma coord_d {x y : Y} (hx : State x) (hy : State y) (i : ℕ) :
    |x i-y i| ≤ d1 x y :=
  (hx.2.2.summable.sub hy.2.2.summable).abs.le_tsum i fun _ _ => abs_nonneg _

set_option maxHeartbeats 600000 in
lemma walk_lip {F : List Y → ℝ} {p C : ℝ} (hf : observable F)
    (hp : 0 ≤ p) (hp' : p ≤ 1) (hC : 0 ≤ C)
    (r P : Y → Y)
    (hr : ∀ x y, State x → State y → ∀ i, |r x i - r y i| ≤ d1 x y)
    (hs : ∀ x, State x → State (P x))
    (hl : ∀ x y, State x → State y → d1 (P x) (P y) ≤ C * d1 x y)
    (g : ℕ → List Y → Y → ℝ)
    (hb : ∀ n w x, State x → |g n w x| ≤ 1)
    (h0 : ∀ w x, g 0 w x = F (w ++ [r x]))
    (hstep : ∀ n w x, State x →
      g (n+1) w x = (1-p)*g n (w ++ [r x]) x +
        p*pairAvg (P x) (payoff (g n (w ++ [r x])) x)) (n : ℕ) (w : List Y) :
    Lips (1+2*C*n) (g n w) := by
  suffices he : ∀ n (u v : List Y) (x y : Y) (D : ℝ), State x → State y →
      Seen D u v → d1 x y ≤ D → |g n u x - g n v y| ≤ (1+2*C*n)*D from
    fun x y hx hy => he n w w x y _ hx hy (Seen.refl _ (d_nn _ _)) le_rfl
  intro m
  induction m with
  | zero =>
    intro u v x y D hx hy h hd
    rw [h0,h0]
    simpa using (h.push (x:=r x) (y:=r y) (fun i => (hr x y hx hy i).trans hd)).test
      ((d_nn _ _).trans hd) hf
  | succ m ih =>
    intro u v x y D hx hy h hd
    have hw := h.push (x:=r x) (y:=r y) (fun i => (hr x y hx hy i).trans hd)
    have ht (v : List Y) : Lips (1+2*C*m) (g m v) :=
      fun z w hz hw => ih v v z w _ hz hw (Seen.refl _ (d_nn _ _)) le_rfl
    rw [hstep m u x hx,hstep m v y hy]
    refine (mix_gap (hs _ hx) (hs _ hy) hx hy hp hp' (hb _ _) (hb _ _)
      (ih _ _ _ _ D hx hy hw hd) ?_).trans ?_
    · intro i j _ _
      refine pay_gap hx hy (show 0 ≤ 1+2*C*(m:ℝ) by positivity)
        (show 0 ≤ 1+2*C*(m:ℝ) by positivity) (ht _) (ht _) i j ?_ ?_
      · intro t ht
        have hsx := cut_sum hx.2.2 i t
        have hsy := cut_sum hy.2.2 i t
        have hnx := cut_nn hx.2.1 i ht
        have hny := cut_nn hy.2.1 i ht
        exact ih _ _ _ _ _ (rank_state hnx hsx) (rank_state hny hsy) hw
          ((TothMixing.rank_l1_contr hnx hny hsx.summable hsy.summable).trans
            ((TothMixing.d1_cut_same_t hx.2.2.summable hy.2.2.summable i ht).trans_le hd))
      · intro hij
        have hsx := join_sum hx.2.2 hij
        have hsy := join_sum hy.2.2 hij
        have hnx := join_nn hx.2.1 i j
        have hny := join_nn hy.2.1 i j
        exact ih _ _ _ _ _ (rank_state hnx hsx) (rank_state hny hsy) hw
          ((TothMixing.rank_l1_contr hnx hny hsx.summable hsy.summable).trans
            ((TothMixing.d1_join_le hx.2.2.summable hy.2.2.summable hij).trans hd))
    · rw [sub_self,abs_zero,Nat.cast_succ]
      linarith only [(hl x y hx hy).trans (mul_le_mul_of_nonneg_left hd hC)]

lemma rp_lip {a p : ℝ} (ha : 0 ≤ a) (ha' : a ≤ 1) (hp : 0 ≤ p) (hp' : p ≤ 1)
    {F : List Y → ℝ} (hf : observable F) (n : ℕ) (w : List Y) :
    Lips (1 + 2*1*n) (rp a p F n w) := by
  refine walk_lip hf hp hp' zero_le_one (scl a) id ?_ (fun _ hx => hx)
    (fun _ _ _ _ => le_of_eq (one_mul _).symm) _ (rp_bound hp hp' hf) (fun _ _ => rfl) ?_ n w
  · intro x y hx hy i
    rw [scl,scl,← mul_sub,abs_mul,abs_of_nonneg ha]
    exact (mul_le_of_le_one_left (abs_nonneg _) ha').trans (coord_d hx hy i)
  · intro m u x _
    rw [rp,op,kernel_eq]
    rfl

lemma ip_lip {a p : ℝ} (ha : 1/8 ≤ a) (ha' : a ≤ 1) (hp : 0 ≤ p) (hp' : p ≤ 1)
    {F : List Y → ℝ} (hf : observable F) (n : ℕ) (w : List Y) :
    Lips (1 + 2*16*n) (ip a p F n w) := by
  have ha0 : 0 < a := by linarith
  refine walk_lip hf hp hp' (by norm_num : (0:ℝ) ≤ 16) id (prob a)
    (fun _ _ hx hy => coord_d hx hy) (fun _ => prob_state ha0 ha') ?_
    _ (ip_bound ha0.le ha' hp hp' hf) (fun _ _ => rfl) ?_ n w
  · intro x y hx hy
    linarith only [prob_lip ha0 ha' hx hy,mul_le_mul_of_nonneg_right ha (d_nn (prob a x) (prob a y))]
  · intro m u x hx
    rw [ip_step,kernel_mix ha0 ha' hx _ (ip_bound ha0.le ha' hp hp' hf _ _)]
    rfl

end
end Path765
