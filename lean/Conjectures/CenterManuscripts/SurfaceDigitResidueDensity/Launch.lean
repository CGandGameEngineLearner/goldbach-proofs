import Mathlib
import Conjectures.CenterManuscripts.SurfaceDigitResidueDensity.Match

/-!
A hypothetical sequence of failed layers would have a successful subsequence by the real
crossing argument. Thus every middle word at every sufficiently large layer works.
-/

namespace SDR
noncomputable section
open Filter Topology Finset
open SurfaceCore SurfaceDigitLength SurfaceGrowthGap SFB
variable {D : Data} {M : ℕ} {F : E} {u w v : Word} {L : LiftHyp D}
variable {W : ℕ → Prop} {S : Setup W} {e b : ℕ} {s t : ℤ} {p : Pt}

-- Size choices as in SFB.setup, with SIO.core_exists to keep the degree bounds.
lemma init (hW : REPred W) :
    ∃ S : Setup W, Nonempty (LiftHyp S.D) ∧ SIO.Budget S.D S.X := by
  obtain ⟨D,X,L,hD,_,hb⟩ := SIO.core_exists W hW
  have hE : Extra D := ⟨hD.cX_lc,hD.cY_lc,hD.wz_lc,hD.wz_lt⟩
  obtain ⟨T1,hT1⟩ := ev_big hD hE X
  obtain ⟨T2,hT2⟩ : Ev (fun T => Sg D T < KS D T) := by
    obtain ⟨_,g1,g2,g3,g4⟩ := degs hD
    exact ev_lt (lo_KS hD) (ob_Sg hD) (by omega)
  obtain ⟨c,r,hlift⟩ := hD.lift
  obtain ⟨d,s,hs⟩ := short_exists L
  let T0 := (max (max T1 T2) 2).toNat
  refine ⟨⟨D,X,hD,T0,by unfold T0;omega,fun T h => hT1 T (by unfold T0 at h;omega),?_,c,r,hlift,d,s,hs⟩,⟨L⟩,hb⟩
  intro T hT j
  have hsg := hT2 T (by unfold T0 at hT;omega)
  rw [seedAt_val]
  have h1 := hD.α_pos T; have h2 := hD.β_pos T; have h3 := hD.γ_pos T; have h4 := hD.S_pos T
  simp only [Sg,Polynomial.eval_add] at hsg
  fin_cases j <;> simp [Polynomial.eval_add] <;> linarith


lemma starter (L : LiftHyp D) (hf : F.Good) (M : ℕ) [NeZero M] (hr : Reduced w) {e : ℕ}
    (he : D.Exact e w) :
    ∃ u, Ready u ∧ D.Exact e u ∧ modPt M (F.v u) = modPt M (F.v w) := by
  by_cases hh : w.head? = some 0
  · obtain ⟨_,hh'⟩ := many L hf M
    obtain ⟨n,T,hT,ht⟩ := hh'.exists
    obtain ⟨x,hx⟩ := card_pos.mp (lt_of_le_of_lt (Nat.zero_le _) hT)
    obtain ⟨_,h1,h2⟩ := ht x hx
    refine ⟨x++w,⟨(reduced_iff_chain _).mpr (h1.1.append ((reduced_iff_chain _).mp hr) ?_),?_⟩,
      h2.exact he,by rw [E.mod_app,h2.2]⟩
    · simp [h1.2.2,hh]
    simp [List.head?_append,h1.2.1]
  exact ⟨w,⟨hr,by intro i hi he;subst i;exact hh hi⟩,he,rfl⟩

lemma link_residue (h : link S.X (S.T b e s) e w p) (he : S.D.Exact e v)
    (hv : modPt (period S.X (S.T b e s) M) (orbAt S.D v (S.T b e s)) =
      modPt (period S.X (S.T b e s) M) (orbAt S.D w (S.T b e s)))
    {q : Pt} (hq : link S.X (S.T b e t) e v q) (ht : (M:ℤ) ∣ t-s) :
    ∀ i, (M:ℤ) ∣ q i-p i := by
  obtain ⟨r,hr,hr'⟩ := h.move (S.size _ _ _) hv
  obtain ⟨f,hf⟩ := S.exact_at he
  have h1 : s ≡ t [ZMOD (M:ℤ)] := Int.modEq_iff_dvd.mpr ht
  have h2 : S.T b e s ≡ S.T b e t [ZMOD (M:ℤ)] :=
    (Int.ModEq.refl _).add ((Int.ModEq.refl _).mul (((Int.ModEq.refl _).add (h1.pow 2)).pow _))
  have h3 : (fun i => (f i).eval (S.T b e s)) = r :=
    ((hf _).eq (S.size _ _ _)).symm.trans (hr.eq (S.size _ _ _))
  have h4 : (fun i => (f i).eval (S.T b e t)) = q :=
    ((hf _).eq (S.size _ _ _)).symm.trans (hq.eq (S.size _ _ _))
  intro i
  rw [← Int.modEq_iff_dvd]
  apply (hr' i).trans
  rw [← h3,← h4]
  exact Setup.eval_mod h2 (f i)

def hit (S : Setup W) (b e M : ℕ) (s : ℤ) (p : Pt) (j B N n : ℕ) (w : Word) :=
  Reduced w ∧ Tall B (w.drop j) ∧ ∃ (t : ℕ) (r : Pt), N ≤ t ∧ t ≤ 240^n ∧
    link S.X (S.T b e t) e w r ∧ dig b (r 2) = t ∧ (M:ℤ) ∣ (t:ℤ)-s ∧
    ∀ i, (M:ℤ) ∣ r i-p i

lemma launch (L : LiftHyp S.D) (hB : SIO.Budget S.D S.X) (hb : 2 ≤ b) (hm : 0 < M)
    (hr : Ready u) (he : S.D.Exact e u) (h : link S.X (S.T b e s) e u p)
    (j B N k : ℕ) :
    ∀ᶠ n : ℕ in atTop, ∀ w : Word, w.length = 8*n+k → Ends 1 1 w →
      Ker L (env S.D (S.T b e s)) (period S.X (S.T b e s) M) w →
      ∃ q : ℕ, hit S b e M s p j B N n (word u w q) := by
  by_contra hn
  have hn' := not_eventually.mp hn
  push Not at hn'
  choose m hm' w hw hw' hk hbad using frequently_atTop.mp hn'
  have hm1 : Tendsto m atTop atTop := tendsto_atTop_mono hm' tendsto_id
  have ha : 1 ≤ S.A := by unfold Setup.A;omega
  have hl := Real.log_pos (show (1:ℝ)<b by exact_mod_cast (show 1<b from hb))
  have hF : 0 < factor S.A b := by unfold factor; positivity
  obtain ⟨φ,q,t,hφ,hq,ht,hu,ht'⟩ := preselect M hm s (logShift S.A S.C) (offset S.X) _
    hF (wt_min u (start_pos S.good) 1) hm1 (k:=k) w (fun n => ⟨hw n,hw' n⟩)
  let v n := word u (w (φ n)) (q n)
  have hv (n) : Reduced (v n) ∧ (v n).head? = some 0 := word_red hr (hw' _)
  have hex (n) : S.D.Exact e (v n) := (hk (φ n)).block.exact he
  choose f hf using fun n => S.exact_at (hex n)
  let r (n : ℕ) (i : I) := (f n i).eval (S.T b e (t n))
  have hp (n) : link S.X (S.T b e (t n)) e (v n) (r n) := hf n _
  have hd := digits_eventually L hB hb ht hv hp (by
    simp only [v,word,wapp]
    exact ⟨hu,ht'.mono fun _ hh => hh.2.2⟩)
  obtain ⟨n,hd',h1,h2,h3⟩ := (hd.and (ht'.and ((hq.eventually (eventually_ge_atTop (max j B))).and
    (ht.eventually (eventually_ge_atTop (N:ℝ)))))).exists
  let a := dig b (r n 2)
  have ht1 : (a:ℤ) = t n := hd'
  have ht2 : N ≤ a := by rw [← ht1] at h3;exact_mod_cast h3
  have ht3 : a ≤ 240^m (φ n) := by
    have hh := h1.2.1;rw [← ht1] at hh;exact_mod_cast hh
  have h4 := h1.1
  have h5 : link S.X (S.T b e a) e (v n) (r n) := by rw [ht1]; exact hp n
  have h6 : (M:ℤ) ∣ (a:ℤ)-s := by rw [ht1];exact h4
  refine hbad (φ n) (q n) ⟨(hv n).1,word_tall (hw' _) (by omega) (by omega),a,r n,
    ht2,ht3,h5,rfl,h6,link_residue h (hex n) ?_ h5 h6⟩
  let F := env S.D (S.T b e s)
  change modPt _ (F.v (block _ _ ++ u)) = modPt _ (F.v u)
  rw [E.mod_app,(hk (φ n)).block.2]

lemma lots (L : LiftHyp S.D) (hB : SIO.Budget S.D S.X) (hb : 2 ≤ b) (hm : 0 < M)
    (hr : Reduced u) (he : S.D.Exact e u) (h : link S.X (S.T b e s) e u p)
    (j B N : ℕ) :
    ∀ᶠ n : ℕ in atTop, ∃ R : Finset Word, 245^n < R.card ∧
      ∀ v ∈ R, hit S b e M s p j B N n v := by
  classical
  let F := env S.D (S.T b e s)
  let P := period S.X (S.T b e s) M
  let : NeZero P := ⟨(period_pos (S.size b e s) hm).ne'⟩
  have hf : F.Good := S.env_good _ _ _
  obtain ⟨v,hv,hv',hv''⟩ := starter L hf P hr he
  obtain ⟨r,hr',hmod⟩ := h.move (M:=M) (v:=v) (S.size _ _ _) hv''
  obtain ⟨k,hk⟩ := many L hf P
  filter_upwards [hk,launch L hB hb hm hv hv' hr' j B N k] with n hn hl
  obtain ⟨T,hT,hT'⟩ := hn
  choose! q hq using fun w hw => hl w (hT' w hw).1 (hT' w hw).2.1 (hT' w hw).2.2
  let g w := word v w (q w)
  have hi : Set.InjOn g (↑T) := fun x hx y hy heq =>
    word_inj ((hT' _ hx).1.trans (hT' _ hy).1.symm) heq
  refine ⟨T.image g, by rw [card_image_of_injOn hi];exact hT,?_⟩
  intro y hy
  obtain ⟨x,hx,rfl⟩ := mem_image.mp hy
  obtain ⟨ha,hb',t,a,h1,h2,h3,h4,h5,h6⟩ := hq x hx
  exact ⟨ha,hb',t,a,h1,h2,h3,h4,h5,fun i =>
    Int.modEq_iff_dvd.mp ((hmod i).trans (Int.modEq_iff_dvd.mpr (h6 i)))⟩

end
end SDR
