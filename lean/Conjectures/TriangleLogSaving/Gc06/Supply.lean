import Conjectures.TriangleLogSaving.Gc06.Pools
import Conjectures.TriangleLogSaving.Gc06.Select
import Conjectures.TriangleLogSaving.Gc06.Witness
import Conjectures.TriangleLogSaving.Gc06.Amount
import Conjectures.TriangleLogSaving.Gc06.Ready

open Finset Filter Real
open scoped BigOperators Classical
noncomputable section
namespace TileC

open scoped Topology

private theorem originData {k : ℕ} {N : ℕ} {s : Ix k → ℤ} {S H x : ℤ} {F : Finset ℤ}
    (h : propRow N s S H false {0} F x) :
    center N s S H x ∧ ∀ d ∈ F, (x+d).toNat.Prime := by
  simpa only [add_zero] using h.2 0 (mem_singleton_self _)

theorem supply (k : ℕ) (hk : 0 < k) :
    ∃ c : ℝ, 0 < c ∧ ∀ n₀ : ℕ, ∃ (N m : ℕ) (v : V k),
      n₀ ≤ N ∧ Ready N m v ∧ c*N ≤ m*(log N)^((7:ℝ)*8^k+1/2) := by
  obtain ⟨s,S,b,u⟩ := layout k
  obtain ⟨c,hc,src⟩ := plenty (spanL S) (by have := u.pos; unfold spanL; omega)
  obtain ⟨B,hB,sel⟩ := selectSites k (keys s S).card
  let D := 1+(k+3)*(extra s).card + k + 2*k*(allF s).card
  obtain ⟨ε,he,hle,hm⟩ := amount k B D (expAux s S b) hk hB c hc
  have hl := tendsto_log_atTop.comp tendsto_natCast_atTop_atTop
  obtain ⟨N₀,hh⟩ := eventually_atTop.1 ((eventually_ge_atTop 2000).and
    ((hl.eventually_ge_atTop 1).and (hm.and (ban k hk (ε/2) (by positivity)))))
  refine ⟨ε,he,?_⟩
  intro n₀
  obtain ⟨N,H,r,hN,hch,hr⟩ := src (max n₀ N₀)
  obtain ⟨hn,hlog,⟨m,hBm,hDm,hm₂,hm₀,bf,bm,byy,hex⟩,cut⟩ := hh N (le_of_max_le_right hN)
  obtain ⟨ra,par,hf,hx⟩ := master u hn hch
  let s' := sm s r
  let S' := S*r
  let H' := high S H r
  obtain ⟨cm,cf⟩ := cut s' S' H' ra
  obtain ⟨⟨X,hX,hX₀⟩,⟨F,hF,hF₀⟩⟩ := mainRows u hn hlog hch hr
  obtain ⟨Y,hY,hY₀⟩ := auxRows u hn hlog hch hr false
  obtain ⟨W,hW,hW₀⟩ := auxRows u hn hlog hch hr true
  let M := X.filter fun x => ∀ d ∈ allF s', (x+d).toNat.Prime → d ∈ full s' 3
  have hMX : X.card ≤ 2*M.card := by
    refine cm X (fun x ht => originData (hX x ht)) (le_trans ?_ hX₀)
    exact mul_le_mul_of_nonneg_right (by linarith) (Nat.cast_nonneg N)
  have hM : B*m ≤ M.card := by
    have := bm _ hX₀
    rw [mul_assoc] at this
    omega
  have hbig : B*m ≤ F.card := by
    have := bf _ hF₀
    rw [mul_assoc] at this
    omega
  have hK : (keys s' S').card ≤ (keys s S).card := by
    unfold s' S'
    rw [lin_keys]
    exact card_image_le
  obtain ⟨U,A,a,t,su,sa,ha,ht,hu,hA,di,inj,no,far,out,order,sep⟩ :=
    sel m hBm (keys s' S') M F Y W hK hM hbig (byy _ hY₀)
      (card_pos.mp (hB.trans_le (byy _ hW₀)))
  let v : V k := ⟨s',S',H',U,A,a,t⟩
  have hD : Dry v := ⟨ra.unit,ra.ss.1,ra.tiny,inj,no,far,out,sep⟩
  have hg : 2*k*(allF s').card ≤ A.card := by
    rw [hA]
    have hl' : (allF s').card ≤ (allF s).card := by
      unfold s'
      rw [lin_all]
      exact card_image_le
    exact le_trans (Nat.mul_le_mul_left _ hl') (by unfold D at hDm; omega)
  have hE : 1+(k+3)*(extra s').card ≤ m := by
    have hl' : (extra s').card ≤ (extra s).card := by
      unfold s'
      rw [lin_extra]
      exact card_image_le
    exact le_trans (Nat.add_le_add_left (Nat.mul_le_mul_left _ hl') _)
      (by unfold D at hDm; omega)
  have wo := witness A t s' S' H' order hg (card_pos.mp (by omega))
  have hready : Ready N m v := by
    refine ready v hD ra hm₂ hu hA di hE (by unfold D at hDm; omega) par hf hx
      (fun x hh => ⟨hX x (mem_filter.mp (su hh)).1,(mem_filter.mp (su hh)).2⟩)
      (fun x hh => hF x (sa hh)) (hW a ha) (fun i => hY _ (ht i)) (wo ?_)
    intro T hT hw
    apply cf T (fun x hx' => originData (hF _ (sa (hT hx'))))
    have ht' : (m:ℝ) ≤ 2*(T.card:ℝ) := by rw [hA] at hw; exact_mod_cast hw
    have := mul_le_mul_of_nonneg_right ht' (show 0 ≤ (log N)^(11*2^k) by positivity)
    linarith only [this,hm₀]
  exact ⟨N,m,v,le_of_max_le_left hN,hready,hm₀.trans (mul_le_mul_of_nonneg_left hex (by positivity))⟩
end TileC
