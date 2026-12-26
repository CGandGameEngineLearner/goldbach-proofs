import Conjectures.Cuts.Refute3b1c3071c808b5d2f135109f.Part03Jet
import Conjectures.Cuts.Refute3b1c3071c808b5d2f135109f.Part04SeamCoefficients
import Conjectures.Cuts.Refute3b1c3071c808b5d2f135109f.Part08DupJumpAxis
import Conjectures.Cuts.Refute3b1c3071c808b5d2f135109f.Part09SliceForms
import Conjectures.Cuts.Refute3b1c3071c808b5d2f135109f.Part10RectNegativeSamples
import Conjectures.Cuts.Refute3b1c3071c808b5d2f135109f.Part11EndPointTie

/- EndJoinPairs -/
section
noncomputable section
open Filter
open scoped Topology
namespace MaxFive.EndPoint.Join

abbrev Idx := Fin 5
abbrev Perm := Equiv.Perm Idx

def Near (f : X → ℝ) (j i k : Idx) : Prop :=
  ∀ᶠ x in 𝓝 (-e5 j), f x = max (x i) (x k)

theorem Near.swap {f : X → ℝ} {j i k : Idx} (h : Near f j i k) : Near f j k i :=
  h.mono fun _ e => e.trans (max_comm _ _)

private theorem small (x y : X) : Tendsto (fun t : ℝ => x + t • y) (𝓝[>] 0) (𝓝 x) := by
  have ht : Tendsto (fun t : ℝ => t) (𝓝[>] 0) (𝓝 0) := nhdsWithin_le_nhds
  simpa using (tendsto_const_nhds (x := x)).add (ht.smul_const y)

private theorem small_both {x : X} {P : X → Prop} (hp : ∀ᶠ y in 𝓝 x, P y) (u : X) :
    ∀ᶠ t : ℝ in 𝓝[>] 0, P (x + t • u) ∧ P (x + (-t) • u) := by
  filter_upwards [(small x u).eventually hp,(small x (-u)).eventually hp] with t a b
  exact ⟨a,by rwa [neg_smul,← smul_neg]⟩

variable {f : X → ℝ} {j k i l b d : Idx}

private theorem kink_hit {x : X} (hx : ∀ᶠ y in 𝓝 x, f y = max (y i) (y l))
    (hi : x i = 0) (hl : x l = 0) (ne : i ≠ l) :
    ∀ᶠ t : ℝ in 𝓝[>] 0, Four.kink f x (e5 i) t = t := by
  have ht : ∀ᶠ t : ℝ in 𝓝[>] 0, 0 < t := self_mem_nhdsWithin
  filter_upwards [small_both hx (e5 i),ht] with t h hp
  rw [Four.kink,h.1,h.2,hx.self_of_nhds]
  simp only [Pi.add_apply,Pi.smul_apply,smul_eq_mul,hi,hl,e5_same,e5_other ne.symm,
    mul_one,mul_zero,zero_add,max_eq_left hp.le,max_eq_right (neg_nonpos.mpr hp.le),max_self]
  ring

private theorem kink_miss {x : X} (hx : ∀ᶠ y in 𝓝 x, f y = max (y b) (y d))
    (hb : i ≠ b) (hd : i ≠ d) :
    ∀ᶠ t : ℝ in 𝓝[>] 0, Four.kink f x (e5 i) t = 0 := by
  filter_upwards [small_both hx (e5 i)] with t h
  rw [Four.kink,h.1,h.2,hx.self_of_nhds]
  simp only [Pi.add_apply,Pi.smul_apply,smul_eq_mul,e5_other hb.symm,e5_other hd.symm,
    mul_zero,add_zero]
  ring

/-- A tie wall present at both axes must be assigned to the same summand.
Compare symmetric differences near the two ends of the plane they span. -/
theorem preserve (hf : Shallow f) (p : Near f j i l) (q : Near f k b d)
    (ij : i ≠ j) (lj : l ≠ j) (ik : i ≠ k) (lk : l ≠ k) (il : i ≠ l) :
    i = b ∨ i = d := by
  by_contra! miss
  have hp : ∀ᶠ x in 𝓝 (-e5 j), f x = max (x i) (x l) := p
  have hq : ∀ᶠ x in 𝓝 (-e5 k), f x = max (x b) (x d) := q
  obtain ⟨c,exc,near,far⟩ := ((Four.kink_exchange hf (-e5 j) (-e5 k) (e5 i)).and
    (((small (-e5 j) (-e5 k)).eventually hp.eventually_nhds).and
     ((small (-e5 k) (-e5 j)).eventually hq.eventually_nhds))).exists
  have at1 := kink_hit near (by simp [e5_other ij,e5_other ik])
    (by simp [e5_other lj,e5_other lk]) il
  have at2 := kink_miss far miss.1 miss.2
  have ht : ∀ᶠ t : ℝ in 𝓝[>] 0, 0 < t := self_mem_nhdsWithin
  obtain ⟨t,ht,he,h1,h2⟩ := (ht.and (exc.and (at1.and at2))).exists
  exact ht.ne' (h1.symm.trans (he.trans h2))

theorem order_pair {a b i k : Idx} (ne : a ≠ b) (ha : a = i ∨ a = k) (hb : b = i ∨ b = k) :
    (i = a ∧ k = b) ∨ (i = b ∧ k = a) := by
  rcases ha with h|h <;> rcases hb with g|g
  · exact (ne (h.trans g.symm)).elim
  · exact .inl ⟨h.symm,g.symm⟩
  · exact .inr ⟨g.symm,h.symm⟩
  · exact (ne (h.trans g.symm)).elim

theorem labels (π : Perm) (x : Idx) :
    x = π 0 ∨ x = π 1 ∨ x = π 2 ∨ x = π 3 ∨ x = π 4 := by
  obtain ⟨r,rfl⟩ := π.surjective x
  fin_cases r <;> simp

variable {w : Form X} {U V : X → ℝ}

theorem complete (h : Half w U V) (hk : 0 < w (e5 k)) (p : Near U j b d)
    (bj : b ≠ j) (dj : d ≠ j) (bk : b ≠ k) (dk : d ≠ k) (bd : b ≠ d)
    (ib : i ≠ b) (id' : i ≠ d) (ik : i ≠ k)
    (lb : l ≠ b) (ld : l ≠ d) (lk : l ≠ k) (il : i ≠ l) :
    Near U k b d ∧ Near V k i l := by
  obtain ⟨ρ,e,hu,hv⟩ := h.pairs k hk
  have q : Near U k (ρ 0) (ρ 1) := hu
  have r : Near V k (ρ 2) (ρ 3) := hv
  have hb := preserve h.su p q bj dj bk dk bd
  have hd := preserve h.su p.swap q dj bj dk bk bd.symm
  have ord := order_pair bd hb hd
  have rem (a : Idx) (ab : a ≠ b) (ad : a ≠ d) (ak : a ≠ k) : a = ρ 2 ∨ a = ρ 3 := by
    rcases labels ρ a with ha|ha|ha|ha|ha
    · rcases ord with qq|qq
      · exact (ab (ha.trans qq.1)).elim
      · exact (ad (ha.trans qq.1)).elim
    · rcases ord with qq|qq
      · exact (ad (ha.trans qq.2)).elim
      · exact (ab (ha.trans qq.2)).elim
    · exact .inl ha
    · exact .inr ha
    · exact (ak (ha.trans e)).elim
  constructor
  · rcases ord with ⟨x,y⟩|⟨x,y⟩
    · rwa [← x,← y]
    · rw [← x,← y]
      exact q.swap
  · rcases order_pair il (rem i ib id' ik) (rem l lb ld lk) with ⟨x,y⟩|⟨x,y⟩
    · rwa [← x,← y]
    · rw [← x,← y]
      exact r.swap

/-- A third positive label cannot be in the common pair, since the other
summand would need three different labels in a single pair. -/
theorem exclude (h : Half w U V) (p : Near V j k l) (q : Near V k j l)
    (jk : j ≠ k) (jl : j ≠ l) (kl : k ≠ l)
    (ji : j ≠ i) (ki : k ≠ i) (li : l ≠ i) : w (e5 i) ≤ 0 := by
  by_contra! pos
  obtain ⟨ρ,_,_,hr⟩ := h.pairs i pos
  have r : Near V i (ρ 2) (ρ 3) := hr
  have hk := preserve h.sv p r jk.symm jl.symm ki li kl
  have hl := preserve h.sv p.swap r jl.symm jk.symm li ki kl.symm
  have hj := preserve h.sv q r jk kl.symm ji li jl
  rcases order_pair jk hj hk with ⟨x,y⟩|⟨x,y⟩ <;> rw [x,y] at hl
  · exact hl.elim jl.symm kl.symm
  · exact hl.elim kl.symm jl.symm

end MaxFive.EndPoint.Join
end
end

/- EndJoinWeights -/
section
noncomputable section
namespace MaxFive.EndPoint.Join

theorem expand (w : Form X) (π : Perm) (x : X) :
    w x = x (π 0) * w (e5 (π 0)) + x (π 1) * w (e5 (π 1)) +
      x (π 2) * w (e5 (π 2)) + x (π 3) * w (e5 (π 3)) + x (π 4) * w (e5 (π 4)) := by
  rw [expansion,← Equiv.sum_comp π (fun i => x i * w (e5 i))]
  simp [Fin.sum_univ_succ,add_assoc]

theorem total {w : Form X} (hu : w unit5 = 0) (π : Perm) :
    w (e5 (π 0)) + w (e5 (π 1)) + w (e5 (π 2)) + w (e5 (π 3)) + w (e5 (π 4)) = 0 := by
  simpa only [unit5,one_mul] using (expand w π unit5).symm.trans hu

theorem rel_scale {c : ℝ} (hp : 0 < c) (x : ℝ) : rel (c*x) = c*rel x := by
  rw [rel,rel,mul_max_of_nonneg _ _ hp.le,mul_zero]

def mean (a b c d e : ℝ) : Form X4 where
  toFun x := -(x 0 * a + x 1 * b + x 2 * c + x 3 * d)/e
  map_add' x y := by simp only [Pi.add_apply]; ring
  map_smul' r x := by simp only [Pi.smul_apply,RingHom.id_apply,smul_eq_mul]; ring

theorem mean_le {a b c d e : ℝ} (ha : a ≤ 0) (hb : b ≤ 0) (hc : c ≤ 0)
    (hd : d ≤ 0) (he : 0 < e) (hs : a+b+c+d+e = 0) (x : X4) :
    mean a b c d e x ≤ fullPeak x := by
  change -(x 0 * a + x 1 * b + x 2 * c + x 3 * d) / e ≤ _
  apply (div_le_iff₀ he).mpr
  linarith only [congrArg (fullPeak x * ·) hs,
    mul_le_mul_of_nonpos_right (fullPeak_ge x 0) ha,
    mul_le_mul_of_nonpos_right (fullPeak_ge x 1) hb,
    mul_le_mul_of_nonpos_right (fullPeak_ge x 2) hc,
    mul_le_mul_of_nonpos_right (fullPeak_ge x 3) hd]

theorem one_normal {w : Form X} (hu : w unit5 = 0) (π : Perm)
    (hp : 0 < w (e5 (π 4))) (only : ∀ i, 0 < w (e5 i) → i = π 4) :
    ∃ (L : Form X4) (c : ℝ), 0 < c ∧ (∀ y, L y ≤ fullPeak y) ∧
      ∀ x, w x = c * wOne π L x := by
  have n (i : Idx) (h : i ≠ 4) : w (e5 (π i)) ≤ 0 :=
    le_of_not_gt fun e => h (π.injective (only _ e))
  refine ⟨_,_,hp,mean_le (n 0 (by decide)) (n 1 (by decide)) (n 2 (by decide))
    (n 3 (by decide)) hp (total hu π),fun x => ?_⟩
  rw [expand w π x,wOne]
  change _ = w (e5 (π 4)) * (x (π 4) -
    (-(x (π 0) * w (e5 (π 0)) + x (π 1) * w (e5 (π 1)) + x (π 2) * w (e5 (π 2)) +
      x (π 3) * w (e5 (π 3))) / w (e5 (π 4))))
  rw [mul_sub,mul_div_cancel₀ _ hp.ne']
  ring

def crest (π : Perm) (x : X) : ℝ :=
  max (max (x (π 0)) (x (π 1)))
    (max (x (π 4)) (x (π 0) + x (π 1) - x (π 4)))

theorem crest_eq (π : Perm) (x : X) :
    crest π x = max (x (π 0)) (x (π 4)) + max (x (π 1)) (x (π 4)) - x (π 4) := by
  rw [crest]
  generalize x (π 0) = a
  generalize x (π 1) = b
  generalize x (π 4) = c
  rcases le_total a c with ha|ha <;> rcases le_total b c with hb|hb
  · rw [max_eq_right ha,max_eq_right hb,max_eq_left (show a+b-c ≤ c by linarith),
      max_eq_right (max_le ha hb)]
    ring
  · rw [max_eq_right ha,max_eq_left hb,max_eq_right (ha.trans hb),
      max_eq_left (max_le hb (by linarith))]
    ring
  · rw [max_eq_left ha,max_eq_right hb,max_eq_left (hb.trans ha),
      max_eq_left (max_le ha (by linarith))]
    ring
  · rw [max_eq_left ha,max_eq_left hb,max_eq_right (show c ≤ a+b-c by linarith),
      max_eq_right (max_le (by linarith) (by linarith))]

/-- At the two exact boundary points, the last branch is positive unless
the negative coefficient of the spare label covers each positive weight. -/
theorem cover {w : Form X} (π : Perm) {p r u v c : ℝ} (hp : 0 < p) (hp' : p < 1)
    (hr : 0 ≤ r) (hw : ∀ x, w x = c * wTwo π p r u v x)
    (dom : ∀ x, w x ≤ 0 → crest π x ≤ peak5 x) :
    max p (1-p) ≤ r := by
  have test (a b : ℝ) (ha : 0 ≤ a) (hb : 0 ≤ b) (eq : p*a + (1-p)*b = r) :
      1 ≤ a+b := by
    let y : X := fun i => ![-a,-b,0,0,(-1 : ℝ)] (π.symm i)
    have wy : w y = 0 := by
      rw [hw,wTwo]
      simp [y]
      right
      linarith only [eq]
    have py : peak5 y = 0 := by
      have hit : peak5 y = y (π 2) := by
        apply peak5_eq
        intro i
        obtain ⟨k,rfl⟩ := π.surjective i
        fin_cases k <;> simp [y,ha,hb]
      simpa [y] using hit
    have low : y (π 0) + y (π 1) - y (π 4) ≤ crest π y :=
      (le_max_right _ _).trans (le_max_right _ _)
    have h := low.trans ((dom y wy.le).trans_eq py)
    simp [y] at h
    linarith only [h]
  apply max_le
  · have s := test (r/p) 0 (div_nonneg hr hp.le) le_rfl
      (by rw [mul_zero,add_zero,mul_div_cancel₀ _ hp.ne'])
    rw [add_zero,le_div_iff₀ hp,one_mul] at s
    exact s
  · have ht := sub_pos.mpr hp'
    have s := test 0 (r/(1-p)) le_rfl (div_nonneg hr ht.le)
      (by rw [mul_zero,zero_add,mul_div_cancel₀ _ ht.ne'])
    rw [zero_add,le_div_iff₀ ht,one_mul] at s
    exact s

theorem two_normal {w : Form X} (hunit : w unit5 = 0) (π : Perm)
    (h0 : 0 < w (e5 (π 0))) (h1 : 0 < w (e5 (π 1)))
    (h2 : w (e5 (π 2)) ≤ 0) (h3 : w (e5 (π 3)) ≤ 0) (h4 : w (e5 (π 4)) ≤ 0)
    (dom : ∀ x, w x ≤ 0 → crest π x ≤ peak5 x) :
    ∃ p r u v c : ℝ, 0 < c ∧ 0 < p ∧ p < 1 ∧ max p (1-p) ≤ r ∧ 0 ≤ u ∧ 0 ≤ v ∧
      r+u+v = 1 ∧ ∀ x, w x = c * wTwo π p r u v x := by
  let c := w (e5 (π 0)) + w (e5 (π 1))
  let p := w (e5 (π 0)) / c
  let r := -w (e5 (π 4)) / c
  let u := -w (e5 (π 2)) / c
  let v := -w (e5 (π 3)) / c
  have hc : 0 < c := add_pos h0 h1
  have hp : 0 < p := div_pos h0 hc
  have hl : p < 1 := (div_lt_one hc).mpr (lt_add_of_pos_right _ h1)
  have hr : 0 ≤ r := div_nonneg (neg_nonneg.mpr h4) hc.le
  have hu : 0 ≤ u := div_nonneg (neg_nonneg.mpr h2) hc.le
  have hv : 0 ≤ v := div_nonneg (neg_nonneg.mpr h3) hc.le
  have sum : r+u+v = 1 := by
    rw [show r+u+v = (-w (e5 (π 4)) + -w (e5 (π 2)) + -w (e5 (π 3))) / c by
      rw [add_div,add_div],div_eq_iff hc.ne',one_mul]
    dsimp only [c]
    linarith only [total hunit π]
  have hw (x : X) : w x = c * wTwo π p r u v x := by
    rw [expand w π x,wTwo]
    dsimp only [p,r,u,v]
    field_simp
    dsimp only [c]
    ring
  exact ⟨p,r,u,v,c,hc,hp,hl,cover π hp hl hr hw dom,hu,hv,sum,hw⟩

end MaxFive.EndPoint.Join
end
end

/- EndJoinThree -/
section
noncomputable section
open Filter
open scoped Topology
namespace MaxFive.EndPoint.Join

variable {w : Form X} {U V : X → ℝ} {π : Perm} {i j : Idx}

theorem less_near (ne : i ≠ j) : ∀ᶠ x : X in 𝓝 (-e5 i), x i < x j :=
  ((continuous_apply i).continuousAt (x := -e5 i)).eventually_lt
    ((continuous_apply j).continuousAt (x := -e5 i)) (by simp [e5_same,e5_other ne.symm])

def tri (π : Perm) (x : X) :=
  max (x (π 0)) (x (π 1)) + max (x (π 0)) (x (π 4)) + max (x (π 1)) (x (π 4))

private theorem tri_template (h0 : 0 < w (e5 (π 0))) (h1 : 0 < w (e5 (π 1)))
    (h4 : 0 < w (e5 (π 4))) : Template w (tri π) := by
  refine ((Template.pair (i := π 0) (k := π 1) ?_).add
    (Template.pair (i := π 0) (k := π 4) ?_)).add (Template.pair (i := π 1) (k := π 4) ?_)
  · exact ⟨π 4,h4,π.injective.ne (by decide),π.injective.ne (by decide)⟩
  · exact ⟨π 1,h1,π.injective.ne (by decide),π.injective.ne (by decide)⟩
  · exact ⟨π 0,h0,π.injective.ne (by decide),π.injective.ne (by decide)⟩

private theorem tri_at_0 (p : Near V (π 0) (π 1) (π 4)) :
    ∀ᶠ x in 𝓝 (-e5 (π 0)), V x = tri π x + (-coord (π 1) - coord (π 4)) x := by
  filter_upwards [p,less_near (show π 0 ≠ π 1 from π.injective.ne (by decide)),
    less_near (show π 0 ≠ π 4 from π.injective.ne (by decide))] with x hx a b
  rw [hx,tri,max_eq_right a.le,max_eq_right b.le]
  simp only [coord,LinearMap.neg_apply,LinearMap.sub_apply,LinearMap.proj_apply]
  ring

private theorem tri_at_1 (p : Near V (π 1) (π 0) (π 4)) :
    ∀ᶠ x in 𝓝 (-e5 (π 1)), V x = tri π x + (-coord (π 0) - coord (π 4)) x := by
  filter_upwards [p,less_near (show π 1 ≠ π 0 from π.injective.ne (by decide)),
    less_near (show π 1 ≠ π 4 from π.injective.ne (by decide))] with x hx a b
  rw [hx,tri,max_eq_left a.le,max_eq_right b.le]
  simp only [coord,LinearMap.neg_apply,LinearMap.sub_apply,LinearMap.proj_apply]
  ring

private theorem tri_at_4 (p : Near V (π 4) (π 0) (π 1)) :
    ∀ᶠ x in 𝓝 (-e5 (π 4)), V x = tri π x + (-coord (π 0) - coord (π 1)) x := by
  filter_upwards [p,less_near (show π 4 ≠ π 0 from π.injective.ne (by decide)),
    less_near (show π 4 ≠ π 1 from π.injective.ne (by decide))] with x hx a b
  rw [hx,tri,max_eq_left a.le,max_eq_left b.le]
  simp only [coord,LinearMap.neg_apply,LinearMap.sub_apply,LinearMap.proj_apply]
  ring

/-- Once all coordinates except the three candidates have been eliminated,
a third positive weight would require three incompatible linear remainders. -/
theorem exclude_last (h : Half w U V)
    (h0 : 0 < w (e5 (π 0))) (h1 : 0 < w (e5 (π 1)))
    (h2 : w (e5 (π 2)) ≤ 0) (h3 : w (e5 (π 3)) ≤ 0)
    (p : Near U (π 0) (π 2) (π 3)) (q0 : Near V (π 0) (π 1) (π 4))
    (q1 : Near V (π 1) (π 0) (π 4)) : w (e5 (π 4)) ≤ 0 := by
  by_contra! h4
  have ends : Near U (π 4) (π 2) (π 3) ∧ Near V (π 4) (π 0) (π 1) := by
    apply complete h h4 p <;> exact π.injective.ne (by decide)
  have aux (k : Idx) (hk : 0 < w (e5 k)) :
      ∃ l : Form X, ∀ᶠ x in 𝓝 (-e5 k), V x = tri π x + l x := by
    rcases labels π k with rfl|rfl|rfl|rfl|rfl
    · exact ⟨_,tri_at_0 q0⟩
    · exact ⟨_,tri_at_1 q1⟩
    · exact (hk.not_ge h2).elim
    · exact (hk.not_ge h3).elim
    · exact ⟨_,tri_at_4 ends.2⟩
  obtain ⟨l,a,hg⟩ := h.glueV_affine (tri_template h0 h1 h4) aux
  have rigid {k : Idx} (hk : 0 < w (e5 k)) (r : Form X)
      (hr : ∀ᶠ x in 𝓝 (-e5 k), V x = tri π x + r x) (z : X) : l z = r z := by
    have hw : w (-e5 k) < 0 := by simpa using hk
    have eq : (fun x => l x) =ᶠ[𝓝 (-e5 k)] (fun x => r x) := by
      filter_upwards [hr,w.continuous_of_finiteDimensional.continuousAt.eventually
        (eventually_lt_nhds hw)] with x hx neg
      have h' := hg x
      rw [hx,rel_of_nonpos neg.le,mul_zero,add_zero] at h'
      exact (add_left_cancel h').symm
    exact congrFun (((Jet.lin l).congr eq).unique (Jet.lin r)) z
  have bad := (rigid h0 _ (tri_at_0 q0) (e5 (π 0))).symm.trans
    (rigid h1 _ (tri_at_1 q1) (e5 (π 0)))
  norm_num [coord,e5] at bad

theorem another (h : Half w U V)
    (h0 : 0 < w (e5 (π 0))) (h1 : 0 < w (e5 (π 1)))
    (p : Near U (π 0) (π 2) (π 3)) (q : Near V (π 0) (π 1) (π 4)) :
    Near U (π 1) (π 2) (π 3) ∧ Near V (π 1) (π 0) (π 4) ∧
      w (e5 (π 2)) ≤ 0 ∧ w (e5 (π 3)) ≤ 0 ∧ w (e5 (π 4)) ≤ 0 := by
  have ends : Near U (π 1) (π 2) (π 3) ∧ Near V (π 1) (π 0) (π 4) := by
    apply complete h h1 p <;> exact π.injective.ne (by decide)
  have h2 : w (e5 (π 2)) ≤ 0 := by
    apply exclude h q ends.2 <;> exact π.injective.ne (by decide)
  have h3 : w (e5 (π 3)) ≤ 0 := by
    apply exclude h q ends.2 <;> exact π.injective.ne (by decide)
  exact ⟨ends.1,ends.2,h2,h3,exclude_last h h0 h1 h2 h3 p q ends.2⟩

end MaxFive.EndPoint.Join
end
end

/- EndJoin -/
section
noncomputable section
open Filter
open scoped Topology
namespace MaxFive.EndPoint
namespace Join

variable {w : Form X} {U V : X → ℝ} {π : Perm}

theorem one (h : Half w U V) (h4 : 0 < w (e5 (π 4)))
    (only : ∀ j, 0 < w (e5 j) → j = π 4)
    (p : Near U (π 4) (π 0) (π 1)) (q : Near V (π 4) (π 2) (π 3)) :
    Nonempty (One w (fun x => max (U x) (V x))) := by
  obtain ⟨L,c,hc,hL,hw⟩ := one_normal h.unit π h4 only
  have hp : Template w (fun x => max (x (π 0)) (x (π 1))) :=
    .pair ⟨π 4,h4,π.injective.ne (by decide),π.injective.ne (by decide)⟩
  have hq : Template w (fun x => max (x (π 2)) (x (π 3))) :=
    .pair ⟨π 4,h4,π.injective.ne (by decide),π.injective.ne (by decide)⟩
  obtain ⟨d,hd⟩ := h.glueU hp (fun j hj => by rw [only j hj]; exact p)
  obtain ⟨a,ha⟩ := h.glueV hq (fun j hj => by rw [only j hj]; exact q)
  refine ⟨π,L,c,a*c,d*c,hc,hL,hw,fun x => ?_⟩
  rw [hd,ha,hw,rel_scale hc,← mul_assoc,← mul_assoc,max_comm]

private theorem crest_template (h0 : 0 < w (e5 (π 0))) (h1 : 0 < w (e5 (π 1))) :
    Template w (crest π) := by
  have h : crest π = (fun x => (max (x (π 0)) (x (π 4)) + max (x (π 1)) (x (π 4))) -
      coord (π 4) x) := funext (crest_eq π)
  rw [h]
  refine ((Template.pair ?_).add (Template.pair ?_)).sub (.lin _)
  · exact ⟨π 1,h1,π.injective.ne (by decide),π.injective.ne (by decide)⟩
  · exact ⟨π 0,h0,π.injective.ne (by decide),π.injective.ne (by decide)⟩

theorem two (h : Half w U V) (h0 : 0 < w (e5 (π 0))) (h1 : 0 < w (e5 (π 1)))
    (p0 : Near U (π 0) (π 2) (π 3)) (q0 : Near V (π 0) (π 1) (π 4)) :
    Nonempty (Two w (fun x => max (U x) (V x))) := by
  obtain ⟨p1,q1,h2,h3,h4⟩ := another h h0 h1 p0 q0
  have only (j : Idx) (hj : 0 < w (e5 j)) : j = π 0 ∨ j = π 1 := by
    rcases labels π j with hj'|hj'|rfl|rfl|rfl
    · exact .inl hj'
    · exact .inr hj'
    · exact (hj.not_ge h2).elim
    · exact (hj.not_ge h3).elim
    · exact (hj.not_ge h4).elim
  have hp : Template w (fun x => max (x (π 2)) (x (π 3))) :=
    .pair ⟨π 0,h0,π.injective.ne (by decide),π.injective.ne (by decide)⟩
  obtain ⟨a,ha⟩ := h.glueU hp fun j hj => by
    rcases only j hj with rfl|rfl
    · exact p0
    · exact p1
  obtain ⟨d,hd⟩ := h.glueV (crest_template h0 h1) fun j hj => by
    rcases only j hj with rfl|rfl
    · filter_upwards [q0,less_near (show π 0 ≠ π 4 from π.injective.ne (by decide))] with x hx lt
      rw [hx,crest_eq,max_eq_right lt.le]
      ring
    · filter_upwards [q1,less_near (show π 1 ≠ π 4 from π.injective.ne (by decide))] with x hx lt
      rw [hx,crest_eq,max_eq_right lt.le]
      ring
  have dom (x : X) (hx : w x ≤ 0) : crest π x ≤ peak5 x := by
    rw [h.eq x hx,hd,rel_of_nonpos hx,mul_zero,add_zero]
    exact le_max_right _ _
  obtain ⟨p,r,u,v,c,hc,hp,hp',hr,hu,hv,hs,hw⟩ := two_normal h.unit π h0 h1 h2 h3 h4 dom
  refine ⟨π,p,r,u,v,c,a*c,d*c,hc,hp,hp',hr,hu,hv,hs,hw,fun x => ?_⟩
  rw [ha,hd,hw,rel_scale hc,← mul_assoc,← mul_assoc]
  rfl

/-- The initially omitted label and the second positive label occupy the
first pair. Put the persistent pair in the next two slots. -/
private def order : Perm :=
  let f : Idx → Idx := ![4,2,0,1,3]
  Equiv.ofBijective f ((Fintype.bijective_iff_surjective_and_card f).mpr ⟨by
    intro i
    fin_cases i
    · exact ⟨2,rfl⟩
    · exact ⟨3,rfl⟩
    · exact ⟨1,rfl⟩
    · exact ⟨4,rfl⟩
    · exact ⟨0,rfl⟩,rfl⟩)

theorem two_right (h : Half w U V) (h4 : 0 < w (e5 (π 4)))
    (hk : 0 < w (e5 (π 2)) ∨ 0 < w (e5 (π 3)))
    (p : Near U (π 4) (π 0) (π 1)) (q : Near V (π 4) (π 2) (π 3)) :
    Nonempty (Two w (fun x => max (U x) (V x))) := by
  rcases hk with h2|h3
  · exact two (π := order.trans π) h h4 h2 p q
  · let ρ := (Equiv.swap (2 : Idx) 3).trans π
    exact two (π := order.trans ρ) h h4 h3 p q.swap

theorem two_left (h : Half w U V) (h4 : 0 < w (e5 (π 4)))
    (hk : 0 < w (e5 (π 0)) ∨ 0 < w (e5 (π 1)))
    (p : Near U (π 4) (π 0) (π 1)) (q : Near V (π 4) (π 2) (π 3)) :
    Nonempty (Two w (fun x => max (U x) (V x))) := by
  let ρ := ((Equiv.swap (0 : Idx) 2).trans (Equiv.swap 1 3)).trans π
  rw [show (fun x => max (U x) (V x)) = (fun x => max (V x) (U x)) from
    funext fun _ => max_comm _ _]
  exact two_right (π := ρ) h.swap h4 hk q p

end Join

open Join in
theorem Half.join {w : Form X} {U V : X → ℝ} (h : Half w U V) :
    Nonempty (One w (fun x => max (U x) (V x))) ∨
    Nonempty (Two w (fun x => max (U x) (V x))) := by
  obtain ⟨j,hj⟩ := pos_exists h.ne h.unit
  obtain ⟨π,he,p,q⟩ := h.pairs j hj
  subst j
  by_cases only : ∀ k, 0 < w (e5 k) → k = π 4
  · exact .inl (one h hj only p q)
  push Not at only
  obtain ⟨k,hk,ne⟩ := only
  right
  rcases labels π k with rfl|rfl|rfl|rfl|e
  · exact two_left h hj (.inl hk) p q
  · exact two_left h hj (.inr hk) p q
  · exact two_right h hj (.inl hk) p q
  · exact two_right h hj (.inr hk) p q
  · exact (ne e).elim

end MaxFive.EndPoint
end
end

/- EndOnePerm -/
section
noncomputable section
namespace MaxFive.EndPoint.One

open EndMin (A B)
variable {w : Form X} {D : X → ℝ} (o : One w D)

def rotate : X4 →ₗ[ℝ] X4 := LinearMap.pi fun i =>
  ![EndMin.coord 2,EndMin.coord 3,EndMin.coord 0,EndMin.coord 1] i

def reverseB : X4 →ₗ[ℝ] X4 := LinearMap.pi fun i =>
  ![EndMin.coord 0,EndMin.coord 1,EndMin.coord 3,EndMin.coord 2] i

def rot (π : Join.Perm) : Join.Perm :=
  ((Equiv.swap (0 : Fin 5) 2).trans (Equiv.swap 1 3)).trans π

def revB (π : Join.Perm) : Join.Perm := (Equiv.swap (2 : Fin 5) 3).trans π

lemma rot_id (π : Join.Perm) (x : X) : rotate (first4 (rot π) x) = first4 π x := by
  ext i
  fin_cases i <;> rfl

lemma rev_id (π : Join.Perm) (x : X) : reverseB (first4 (revB π) x) = first4 π x := by
  ext i
  fin_cases i <;> rfl

lemma rot_w (x : X) : wOne (rot o.π) (o.L.comp rotate) x = wOne o.π o.L x := by
  rw [wOne,wOne,LinearMap.comp_apply,rot_id]
  rfl

lemma rev_w (x : X) : wOne (revB o.π) (o.L.comp reverseB) x = wOne o.π o.L x := by
  rw [wOne,wOne,LinearMap.comp_apply,rev_id]
  rfl

def exchange : One w D where
  π := rot o.π
  L := o.L.comp rotate
  a := o.d
  d := o.a
  c := o.c
  hc := o.hc
  hL x := by
    refine (o.hL (rotate x)).trans_eq ?_
    rw [EndMin.peak,EndMin.peak]
    exact max_comm (B x) (A x)
  hw x := by rw [o.rot_w,o.hw]
  eq x := by
    rw [o.rot_w,o.eq,max_comm]
    rfl

def reverse : One w D where
  π := revB o.π
  L := o.L.comp reverseB
  a := o.a
  d := o.d
  c := o.c
  hc := o.hc
  hL x := by
    refine (o.hL (reverseB x)).trans_eq ?_
    rw [EndMin.peak,EndMin.peak]
    change max (A x) (max (x 3) (x 2)) = _
    rw [max_comm (x 3)]
    rfl
  hw x := by rw [o.rev_w,o.hw]
  eq x := by
    rw [o.rev_w,o.eq,max_comm (x (o.π 2))]
    rfl

def corners (a b : ℝ) : X4 := ![a,a,b,b]

lemma L_const (a : ℝ) : o.L (corners a a) = a := by
  have p := o.hL (corners a a)
  have n := o.hL (-corners a a)
  rw [map_neg] at n
  have hp : fullPeak (corners a a) = a := by simp [EndMin.peak,A,B,corners]
  have hn : fullPeak (-corners a a) = -a := by simp [EndMin.peak,A,B,corners]
  rw [hp] at p
  rw [hn] at n
  linarith only [p,n]

def e : X4 := ![0,0,0,1]

include o in
lemma oriented : ∃ n : One w D, 0 < n.L e := by
  have h : e + reverseB e + rotate e + rotate (reverseB e) = corners 1 1 := by
    ext i
    fin_cases i
    · change (0:ℝ) + 0 + 0 + 1 = 1
      norm_num
    · change (0:ℝ) + 0 + 1 + 0 = 1
      norm_num
    · change (0:ℝ) + 1 + 0 + 0 = 1
      norm_num
    · change (1:ℝ) + 0 + 0 + 0 = 1
      norm_num
  have k := o.L_const 1
  rw [← h,map_add,map_add,map_add] at k
  by_cases hi : 0 < o.L e
  · exact ⟨o,hi⟩
  by_cases hj : 0 < o.L (reverseB e)
  · exact ⟨o.reverse,hj⟩
  by_cases ht : 0 < o.L (rotate e)
  · exact ⟨o.exchange,ht⟩
  exact ⟨o.exchange.reverse,show 0 < o.L (rotate (reverseB e)) by
    linarith only [k,hi,hj,ht]⟩

end MaxFive.EndPoint.One
end
end

/- EndOneSlice -/
section
noncomputable section
namespace MaxFive.EndPoint.One

open EndMin (A B)
variable {w : Form X} {D : X → ℝ} (o : One w D)

def place (x : X4) (t : ℝ) := SliceCore.tuple o.π (x 0) (x 1) (x 2) (x 3) t

lemma first (x : X4) (t : ℝ) : first4 o.π (o.place x t) = x := by
  simp only [place,SliceCore.tuple,first4,Equiv.symm_apply_apply]
  ext i
  fin_cases i <;> rfl

lemma M_place (x : X4) (t : ℝ) : peak5 (o.place x t) = max (fullPeak x) t := by
  rw [SliceCore.peak_perm o.π,EndMin.peak]
  simp only [place,SliceCore.tuple,Equiv.symm_apply_apply]
  rfl

lemma D_place (x : X4) (t : ℝ) : D (o.place x t) =
    max (B x + o.a * rel (t-o.L x)) (A x + o.d * rel (t-o.L x)) := by
  rw [o.eq,wOne,o.first]
  simp only [place,SliceCore.tuple,Equiv.symm_apply_apply]
  rfl

lemma place_add (x y : X4) (s t : ℝ) : o.place x s + o.place y t = o.place (x+y) (s+t) := by
  ext i
  obtain ⟨j,rfl⟩ := o.π.surjective i
  fin_cases j <;> simp [place,SliceCore.tuple]

def tang (R : X4 →ₗ[ℝ] X4) (l : Form X4) : X4 →ₗ[ℝ] X where
  toFun x := o.place (R x) (l x)
  map_add' x y := by rw [map_add,map_add,o.place_add]
  map_smul' r x := by
    rw [map_smul,map_smul]
    ext i
    obtain ⟨j,rfl⟩ := o.π.surjective i
    fin_cases j <;> simp [place,SliceCore.tuple]

lemma tang_add (R : X4 →ₗ[ℝ] X4) (l : Form X4) (x : X4) (t : ℝ) (y : X4) :
    o.place x t + o.tang R l y = o.place (x + R y) (t + l y) := o.place_add _ _ _ _

lemma A_zero : A (0 : X4) = 0 := max_self _
lemma B_zero : B (0 : X4) = 0 := max_self _

lemma A_corners (a b : ℝ) : A (corners a b) = a := max_self a
lemma B_corners (a b : ℝ) : B (corners a b) = b := max_self b

lemma A_shift (a b : ℝ) (x : X4) : A (corners a b + x) = a + A x :=
  max_add_add_left _ _ _

lemma B_shift (a b : ℝ) (x : X4) : B (corners a b + x) = b + B x :=
  max_add_add_left _ _ _

lemma A_shallow : Shallow A := by
  convert (Shallow.lin (EndMin.coord 0)).add
    (Shallow.hinge (EndMin.coord 1 - EndMin.coord 0)) using 1
  funext x
  change max (x 0) (x 1) = x 0 + max 0 (x 1-x 0)
  rw [← max_add_add_left,add_zero,add_sub_cancel]

lemma jetA : Jet A 0 A := A_shallow.jet_zero

lemma jetB : Jet B 0 B :=
  (Jet.lin (EndMin.coord 2)).max_eq (Jet.lin (EndMin.coord 3)) rfl

lemma jetL (l : Form X4) : Jet (fun y => l y) 0 (fun y => l y) := Jet.lin l

lemma jet_shift {F J : X4 → ℝ} (a : ℝ) (h : Jet F 0 J) :
    Jet (fun y => a + F y) 0 J := by
  simpa only [zero_add] using (Jet.const a).add h

lemma top (L : Form X4) : ∃ x, A x = 0 ∧ B x = 1 ∧ L x ≤ 0 := by
  rcases le_total (L EndMin.d) 0 with h|h
  · exact ⟨EndMin.d,by norm_num [A,EndMin.d],by norm_num [B,EndMin.d],h⟩
  · exact ⟨-EndMin.d,by norm_num [A,EndMin.d],by norm_num [B,EndMin.d],
      by rw [map_neg]; exact neg_nonpos.mpr h⟩

end MaxFive.EndPoint.One
end
end

/- EndOnePos -/
section
noncomputable section
namespace MaxFive.EndPoint.One
open EndMin (A B)
variable {w : Form X} {D : X → ℝ} {s : ℝ} (o : One w D)

lemma no_third (h : CanMin (fun x => fullPeak x - max (A x) (o.L x))) : False := by
  obtain ⟨U,V,hu,hv,he⟩ := h
  exact endMin o.hL hu hv he

lemma upper_cases (p q c : ℝ) (hp : q ≤ p) (ht : q = p → p < c) :
    ∃ J, Jet (fun x => max (max (p+A x) (q+B x)) (c+o.L x)) 0 J ∧
      (CanMin (fun x => fullPeak x - J x) → False) := by
  have ha := jet_shift p jetA
  have hb := jet_shift q jetB
  have hc := jet_shift c (jetL o.L)
  have ea : p + A 0 = p := by rw [A_zero,add_zero]
  have eb : q + B 0 = q := by rw [B_zero,add_zero]
  have ec : c + o.L 0 = c := by rw [map_zero,add_zero]
  have em : max (p+A 0) (q+B 0) = p := by rw [ea,eb,max_eq_left hp]
  rcases lt_or_eq_of_le hp with h|h
  · have j := ha.max_left hb (by rw [ea,eb]; exact h)
    rcases lt_trichotomy p c with e|e|e
    · exact ⟨_,j.max_right hc (by rw [em,ec]; exact e),
        fun k => k.not_sub_peak (.lin o.L)⟩
    · exact ⟨_,j.max_eq hc (by rw [em,ec]; exact e),o.no_third⟩
    · exact ⟨_,j.max_left hc (by rw [em,ec]; exact e),fun k => k.not_sub_peak A_shallow⟩
  have j := ha.max_eq hb (by rw [ea,eb,h])
  exact ⟨_,j.max_right hc (by rw [em,ec]; exact ht h),fun k => k.not_sub_peak (.lin o.L)⟩

lemma pos_bound (h : Balance w D s) (hs : s = 1) : o.a ≤ 0 := by
  obtain ⟨x,hx,kx,hl⟩ := top o.L
  have t := h.le_peak hs (o.place x (1+o.L x))
  rw [o.D_place,o.M_place,EndMin.peak,hx,kx,add_sub_cancel_right,
    rel_of_nonneg zero_le_one,mul_one,max_eq_right zero_le_one,
    max_eq_left (show 1+o.L x ≤ 1 by linarith only [hl])] at t
  simpa using (le_max_left _ _).trans t

lemma pos_test (h : Balance w D s) (hs : s = 1) (hd : o.d ≤ o.a) : False := by
  let x := corners (-o.d) (-o.a)
  let r := 1 + o.L x
  let z := o.place x r
  let R := o.tang LinearMap.id o.L
  have ht : -o.a = -o.d → -o.d < r := by
    intro e
    unfold r x
    rw [e,o.L_const]
    linarith
  have hD (y : X4) : D (z + R y) = fullPeak y := by
    unfold z R r x
    rw [o.tang_add,LinearMap.id_apply,o.D_place,map_add,A_shift,B_shift,
      show (1 + o.L (corners (-o.d) (-o.a)) + o.L y) -
        (o.L (corners (-o.d) (-o.a)) + o.L y) = 1 by ring,
      rel_of_nonneg zero_le_one,mul_one,mul_one,EndMin.peak,max_comm]
    congr 1 <;> ring
  have hM (y : X4) : peak5 (z + R y) = max (max (-o.d+A y) (-o.a+B y)) (r+o.L y) := by
    unfold z R x
    rw [o.tang_add,LinearMap.id_apply,o.M_place,EndMin.peak,A_shift,B_shift]
  have hp : 0 < s * (peak5 z - D z) := by
    have vd := hD 0
    have vm := hM 0
    rw [map_zero,add_zero,EndMin.peak,A_zero,B_zero,max_self] at vd
    rw [map_zero,add_zero,A_zero,B_zero,add_zero,add_zero,map_zero,add_zero] at vm
    rw [hs,one_mul,vd,sub_zero,vm]
    have ha := o.pos_bound h hs
    rcases lt_or_eq_of_le hd with e|e
    · exact lt_of_lt_of_le (neg_pos.mpr (e.trans_le ha))
        ((le_max_left _ _).trans (le_max_left _ _))
    · exact lt_of_le_of_lt (neg_nonneg.mpr (hd.trans ha))
        ((ht (congrArg Neg.neg e.symm)).trans_le (le_max_right _ _))
  obtain ⟨J,hj,bad⟩ := o.upper_cases (-o.d) (-o.a) r (neg_le_neg hd) ht
  have jm : Jet (fun y => peak5 (z + R y)) 0 J := by rw [funext hM]; exact hj
  have jd : Jet (fun y => D (z + R y)) 0 fullPeak := by
    rw [funext hD]
    exact Jet.zero_of_hom fun h y => by
      rw [EndMin.peak,EndMin.peak,A,B,A,B]
      simp only [Pi.smul_apply,smul_eq_mul,mul_max_of_nonneg _ _ h]
  exact bad (h.both hp jm jd).2

include o in
lemma pos_impossible (h : Balance w D s) (hs : s = 1) : False := by
  rcases le_total o.d o.a with e|e
  · exact o.pos_test h hs e
  · exact o.exchange.pos_test h hs e

end MaxFive.EndPoint.One
end
end

/- EndOneNeg -/
section
noncomputable section
namespace MaxFive.EndPoint.One
open EndMin (A B)
variable {w : Form X} {D : X → ℝ} {s : ℝ} (o : One w D)

def keep : X4 →ₗ[ℝ] X4 := LinearMap.pi fun i =>
  ![EndMin.coord 0,EndMin.coord 1,EndMin.coord 2,0] i

def drift : Form X4 := EndMin.coord 3 - o.L.comp keep
def base := o.place (-e) 0
def probe := o.tang keep (EndMin.coord 3)
def cut (y : X4) := max (y 2) (-1)

lemma A_probe (y : X4) : A (-e + keep y) = A y := by
  change max (-0+y 0) (-0+y 1) = _
  rw [neg_zero,zero_add,zero_add]
  rfl

lemma B_probe (y : X4) : B (-e + keep y) = cut y := by
  change max (-0+y 2) (-1+0) = _
  rw [neg_zero,zero_add,add_zero]
  rfl

lemma cut_zero : cut 0 = 0 := max_eq_left (by norm_num)

lemma cut_jet : Jet cut 0 (fun y => y 2) :=
  (jetL (EndMin.coord 2)).max_left (Jet.const (-1)) (show (-1 : ℝ) < 0 by norm_num)

lemma M_jet : Jet (fun y => peak5 (o.base + o.probe y)) 0 fullPeak := by
  have h (y : X4) : peak5 (o.base + o.probe y) = max (max (A y) (cut y)) (y 3) := by
    rw [base,probe,o.tang_add,o.M_place,EndMin.peak,A_probe,B_probe,zero_add]
    rfl
  rw [funext h]
  have j := (jetA.max_eq cut_jet (A_zero.trans cut_zero.symm)).max_eq
    (jetL (EndMin.coord 3)) (by rw [A_zero,cut_zero,max_self];rfl)
  have v : (fullPeak : X4 → ℝ) = (fun y => max (max (A y) (y 2)) (y 3)) := by
    funext y
    rw [EndMin.peak,max_assoc]
    rfl
  rw [v]
  exact j

lemma D_probe (y : X4) : D (o.base + o.probe y) =
    max (cut y + o.a * rel (o.L e + o.drift y)) (A y + o.d * rel (o.L e + o.drift y)) := by
  rw [base,probe,o.tang_add,o.D_place,A_probe,B_probe,zero_add,map_add,map_neg]
  have eq : EndMin.coord 3 y - (-o.L e + o.L (keep y)) = o.L e + o.drift y := by
    rw [drift,LinearMap.sub_apply,LinearMap.comp_apply]
    ring
  rw [eq]

lemma no_three (l : Form X4) (a : ℝ)
    (h : CanMin (fun y => fullPeak y - max (y 2+a*l y) (A y+a*l y))) : False := by
  obtain ⟨U,V,hu,hv,he⟩ := h.add_shallow ((Shallow.lin l).mul a)
  apply endMin (L := EndMin.coord 2) (fun y => fullPeak_ge y 2) hu hv
  intro y
  rw [← he]
  change fullPeak y - max (A y) (y 2) =
    fullPeak y - max (y 2+a*l y) (A y+a*l y) + a*l y
  rw [max_add_add_right,max_comm (y 2)]
  ring

lemma D_cases (hp : 0 < o.L e) :
    ∃ Q, Jet (fun y => D (o.base + o.probe y)) 0 Q ∧
      (CanMin (fun y => fullPeak y - Q y) → False) := by
  have h := (jet_shift (o.L e) (jetL o.drift)).rel_of_pos (by rw [map_zero,add_zero];exact hp)
  have ha := cut_jet.add (h.mul o.a)
  have hd := jetA.add (h.mul o.d)
  rw [funext o.D_probe]
  rcases lt_trichotomy o.a o.d with e'|e'|e'
  · refine ⟨_,ha.max_right hd ?_,fun k => k.not_sub_peak
      (A_shallow.add ((Shallow.lin o.drift).mul o.d))⟩
    rw [cut_zero,A_zero,map_zero,add_zero,rel_of_nonneg hp.le,zero_add,zero_add]
    exact mul_lt_mul_of_pos_right e' hp
  · refine ⟨_,ha.max_eq hd ?_,?_⟩
    · rw [e',cut_zero,A_zero]
    · intro k
      rw [e'] at k
      exact no_three o.drift o.d k
  · refine ⟨_,ha.max_left hd ?_,fun k => k.not_sub_peak
      ((Shallow.lin (EndMin.coord 2)).add ((Shallow.lin o.drift).mul o.a))⟩
    rw [cut_zero,A_zero,map_zero,add_zero,rel_of_nonneg hp.le,zero_add,zero_add]
    exact mul_lt_mul_of_pos_right e' hp

lemma neg_bound (h : Balance w D s) (hs : s = -1) : 1 ≤ max o.a o.d := by
  have t := h.ge_peak hs (o.place 0 1)
  rw [o.M_place,o.D_place,EndMin.peak,A_zero,B_zero,max_self,max_eq_right zero_le_one,
    map_zero,sub_zero,rel_of_nonneg zero_le_one,mul_one,mul_one,zero_add,zero_add] at t
  exact t

lemma neg_test (h : Balance w D s) (hs : s = -1) (hp : 0 < o.L e) : False := by
  have e₀ : peak5 o.base = 0 := by
    rw [base,o.M_place,EndMin.peak]
    norm_num [A,B,e]
  have e₁ : D o.base = max o.a o.d * o.L e := by
    have b := o.D_probe 0
    rw [map_zero,add_zero,cut_zero,A_zero,map_zero,add_zero,rel_of_nonneg hp.le,
      zero_add,zero_add] at b
    rw [b,max_mul_of_nonneg _ _ hp.le]
  have pos : 0 < s * (peak5 o.base - D o.base) := by
    rw [hs,e₀,e₁,neg_one_mul,zero_sub,neg_neg]
    exact mul_pos (zero_lt_one.trans_le (o.neg_bound h hs)) hp
  obtain ⟨Q,j,bad⟩ := o.D_cases hp
  exact bad (h.both pos o.M_jet j).1

end MaxFive.EndPoint.One
end
end

/- EndOne -/
section
noncomputable section
namespace MaxFive.EndPoint

theorem One.impossible {w : Form X} {D : X → ℝ} {s : ℝ}
    (o : One w D) (h : Balance w D s) : False := by
  rcases h.sign with hs|hs
  · exact o.pos_impossible h hs
  · obtain ⟨n,hp⟩ := o.oriented
    exact n.neg_test h hs hp

end MaxFive.EndPoint
end
end

/- EndPoint -/
section
noncomputable section
namespace MaxFive
namespace EndPoint.Two
variable {w : Form X} {D : X → ℝ} {s : ℝ} (o : Two w D)

private lemma mirror_weight (x : X) :
    wTwo ((Equiv.swap 0 1).trans o.π) (1-o.p) o.r o.u o.v x = wTwo o.π o.p o.r o.u o.v x := by
  rw [wTwo, wTwo, sub_sub_cancel, add_comm (o.p * _)]
  rfl

def mirror : Two w D where
  π := (Equiv.swap 0 1).trans o.π
  p := 1-o.p
  r := o.r
  u := o.u
  v := o.v
  c := o.c
  a := o.a
  d := o.d
  hc := o.hc
  hp := sub_pos.mpr o.hp'
  hp' := by linarith only [o.hp]
  hr := by rw [sub_sub_cancel, max_comm]; exact o.hr
  hu := o.hu
  hv := o.hv
  sum := o.sum
  hw x := by rw [o.mirror_weight, o.hw]
  eq x := by
    rw [o.mirror_weight, o.eq, max_comm (x (o.π 0)) (x (o.π 1)), add_comm (x (o.π 0)) (x (o.π 1))]
    rfl

private theorem balanced (h : Balance w D s) (ht : (1-o.r)*o.tau < 1) (hr : o.r = 1/2) :
    False := by
  have ha : o.a < o.r⁻¹ + o.d := by
    rw [hr, tau] at ht
    rw [hr]
    norm_num
    linarith only [ht]
  have hs := o.pos h
  have jm := o.bottom_data.2.2.1
  have jf := o.bottom_linear ha
  rcases lt_or_eq_of_le (o.bottom.le h hs) with he | he
  · have hp : 0 < s * (o.bottom.M 0 - o.bottom.F 0) := by
      rw [hs, one_mul]
      exact sub_pos.mpr he
    exact (o.bottom.both h hp jm jf).1.not_sub_peak (.lin _)
  exact o.bottom.zero h hs he.symm jm jf

include o in
theorem impossible (h : Balance w D s) : False := by
  rcases lt_trichotomy ((1-o.r)*o.tau) 1 with ht | ht | ht
  · by_cases hp : 0 < o.r-1+o.p
    · exact o.small h ht hp
    by_cases hp' : 0 < o.r-1+(1-o.p)
    · exact o.mirror.small h ht hp'
    exact o.balanced h ht (by linarith only [hp, hp', o.hr₁, o.hr₂])
  · exact o.edge h ht
  · exact o.large h ht

end EndPoint.Two

theorem Twin.Parallel.no_endpoint {m : Twin} (h : m.Parallel 0 0) : False := by
  rcases h.endpoint_half.join with ha | hb
  · obtain ⟨a⟩ := ha
    exact a.impossible h.endpoint_balance
  · obtain ⟨b⟩ := hb
    exact b.impossible h.endpoint_balance

end MaxFive
end
end

/- Profile -/
section
noncomputable section
open Finset Filter
open scoped Topology

namespace MaxFive

/-- A single choice of the even part valid at all general points of W. -/
structure Profile (W : Submodule ℝ X) (f : X → ℝ) where
  K : X → ℝ
  P : Form X
  S : Finset (Form X)
  core : JetCore f W K P
  reg : ∀ z, GeneralPoint W S z → ∃ Q, RegularPair f W z K P Q

def Shallow.profile {f : X → ℝ} (hf : Shallow f) (W : Submodule ℝ X) : Profile W f :=
  let p := hf.generic_pair W
  ⟨p.choose, p.choose_spec.choose, p.choose_spec.choose_spec.choose,
    p.choose_spec.choose_spec.choose_spec.1, p.choose_spec.choose_spec.choose_spec.2⟩

namespace Profile
variable {W : Submodule ℝ X} {f : X → ℝ} (p : Profile W f) {z : X}

def Q (z : X) : Form X := by
  classical
  exact if h : GeneralPoint W p.S z then (p.reg z h).choose else 0

def d (z y : X) := p.K y + p.P y + p.Q z y

lemma pair (h : GeneralPoint W p.S z) : RegularPair f W z p.K p.P (p.Q z) := by
  rw [Q, dite_eq_left h]
  exact (p.reg z h).choose_spec

lemma jet (h : GeneralPoint W p.S z) : Jet f z (p.d z) := (p.pair h).pos

lemma Q_neg (h : GeneralPoint W p.S z) (y : X) : p.Q (-z) y = -p.Q z y := by
  have e := congrFun ((p.pair h.neg).pos.unique (p.pair h).neg) y
  linarith only [e]

lemma d_neg (z y : X) : p.d z (-y) = p.K y - p.P y - p.Q z y := by
  rw [d, p.core.even, map_neg, map_neg]
  ring

lemma d_sum (z y : X) : p.d z y + p.d z (-y) = 2 * p.K y := by
  rw [p.d_neg, d]
  ring

lemma d_pair (h : GeneralPoint W p.S z) (y : X) :
    p.d z y + p.d (-z) y = 2 * (p.K y + p.P y) := by
  rw [d,d,p.Q_neg h]
  ring

lemma d_cross (h : GeneralPoint W p.S z) (y : X) :
    p.d z y - p.d (-z) (-y) = f y - f (-y) := by
  rw [p.d_neg,d,p.Q_neg h,p.core.odd]
  ring

lemma d_zero (h : GeneralPoint W p.S z) (hz : f z = 0) (w : X) (hw : w ∈ W) :
    p.d z w = 0 := by
  rw [d,p.core.on_subspace hw,zero_add]
  exact (p.pair h).pos_zero hz _ hw

def loss (z y : X) := relJet (-f z) (-p.d z y)

lemma loss_jet (h : GeneralPoint W p.S z) :
    Jet (fun x => rel (-f x)) z (p.loss z) := (p.jet h).neg.rectify

lemma loss_zero (h : 0 < f z) (y : X) : p.loss z y = 0 :=
  relJet_neg (neg_neg_of_pos h) _

lemma loss_at (h : f z = 0) (y : X) : p.loss z y = rel (-p.d z y) := by
  rw [loss,h,neg_zero,relJet_zero]

lemma loss_nonneg (h : 0 ≤ f z) (y : X) : 0 ≤ p.loss z y := by
  rcases eq_or_lt_of_le h with e|e
  · rw [p.loss_at e.symm]; exact rel_nonneg _
  rw [p.loss_zero e]

lemma loss_pos (h : 0 ≤ f z) {y : X} (e : 0 < p.loss z y) :
    f z = 0 ∧ p.loss z y = -p.d z y := by
  rcases eq_or_lt_of_le h with k|k
  · rw [p.loss_at k.symm] at e ⊢
    refine ⟨k.symm,rel_of_nonneg (le_of_not_gt fun r => ?_)⟩
    rw [rel_of_nonpos r.le] at e
    exact lt_irrefl _ e
  rw [p.loss_zero k] at e
  exact (lt_irrefl _ e).elim

lemma loss_pair_min (h : f z = 0) (y : X) : -2*p.K y ≤ p.loss z y + p.loss z (-y) := by
  rw [p.loss_at h,p.loss_at h]
  linarith only [p.d_sum z y, le_rel (-p.d z y), le_rel (-p.d z (-y))]

lemma loss_pair_eq (h : 0 ≤ f z) {y : X} (a : 0 < p.loss z y)
    (b : 0 < p.loss z (-y)) : p.loss z y + p.loss z (-y) = -2*p.K y := by
  rw [(p.loss_pos h a).2,(p.loss_pos h b).2]
  linarith only [p.d_sum z y]

end Profile

namespace Twin

structure Field (m : Twin) (W : Submodule ℝ X) where
  n : Profile W m.N
  t : Profile W m.T
  u : Profile W m.u.g
  v : Profile W m.v.g

def field (m : Twin) (W : Submodule ℝ X) : Field m W :=
  ⟨m.shN.profile W, m.shT.profile W, m.u.sh.profile W, m.v.sh.profile W⟩

namespace Field
variable {m : Twin} {W : Submodule ℝ X} (F : Field m W)

structure Good (z : X) : Prop where
  n : GeneralPoint W F.n.S z
  t : GeneralPoint W F.t.S z
  u : GeneralPoint W F.u.S z
  v : GeneralPoint W F.v.S z

variable {F} {z : X}

lemma Good.mem (h : F.Good z) : z ∈ W := h.n.mem

lemma Good.neg (h : F.Good z) : F.Good (-z) := ⟨h.n.neg,h.t.neg,h.u.neg,h.v.neg⟩

def swap (F : Field m W) : Field m.swap W := ⟨F.n,F.t,F.v,F.u⟩

lemma Good.swap (h : F.Good z) : F.swap.Good z := ⟨h.n,h.t,h.v,h.u⟩

lemma exists_good (F : Field m W) (S : Finset (Form X)) {x : X} (hx : x ∈ W)
    {U : Set X} (e : U ∈ 𝓝[↑W] x) :
    ∃ z ∈ U, F.Good z ∧ GeneralPoint W S z := by
  classical
  let R := F.n.S ∪ F.t.S ∪ F.u.S ∪ F.v.S ∪ S
  obtain ⟨z,hz,h⟩ := GeneralPoint.exists_in R hx e
  exact ⟨z,hz,⟨h.mono (by intro a ha; simp [R,ha]),h.mono (by intro a ha; simp [R,ha]),
    h.mono (by intro a ha; simp [R,ha]),h.mono (by intro a ha; simp [R,ha])⟩,
    h.mono (by intro a ha; simp [R,ha])⟩

end Field
end Twin
end MaxFive
end
end

/- TwinJets -/
section
noncomputable section
open Filter
open scoped Topology

namespace MaxFive

namespace PairGate

/-- Difference of rectified jets for a given increment of the positive end. -/
def step (u : PairGate) (y : X) (l : ℝ) := u.s * rel l - u.s * rel (l - u.delta y)

lemma jetGap {u : PairGate} {z : X} {D : X → ℝ} (hd : Jet u.g z D)
    (hz : u.g z = 0) (hw : u.w z = 0) :
    Jet u.gap z (fun y => u.step y (D y)) := by
  have e : Jet u.minus.g z (fun y => D y - u.delta y) := hd.sub (.lin _)
  exact ((hd.rel_of_zero hz).mul u.s).sub
    ((e.rel_of_zero ((u.minus_eq z hw).trans hz)).mul u.s)

lemma jetMinus {u : PairGate} {z : X} {D : X → ℝ} (hd : Jet u.g z D)
    (hz : u.g z = 0) (hw : u.w z = 0) :
    Jet u.minus.val z (fun y => u.s * rel (D y - u.delta y)) := by
  have e : Jet u.minus.g z (fun y => D y - u.delta y) := hd.sub (.lin _)
  exact (e.rel_of_zero ((u.minus_eq z hw).trans hz)).mul u.s

lemma step_zero {u : PairGate} {y : X} (e : u.w y = 0) (l : ℝ) : u.step y l = 0 := by
  rw [step,u.w_zero _ e,sub_zero,sub_self]

end PairGate

namespace Twin.Field

variable {m : Twin} {W : Submodule ℝ X} (F : m.Field W) {z : X}

def am (z y : X) := F.n.d z y - F.t.d z y - m.β y -
  m.e * m.u.s * (F.u.d z y - m.u.delta y) - m.f * m.v.s * (F.v.d z y - m.v.delta y)

def ap (z y : X) := F.n.d z y - F.t.d z y + m.α y -
  m.e * m.u.s * F.u.d z y - m.f * m.v.s * F.v.d z y

def total (z y : X) := F.t.loss z y + F.n.loss z y

lemma am_jet (h : F.Good z) : Jet m.Am z (F.am z) :=
  ((((F.n.jet h.n).sub (F.t.jet h.t)).sub (.lin m.β)).sub
    (((F.u.jet h.u).sub (.lin m.u.delta)).mul (m.e * m.u.s))).sub
      (((F.v.jet h.v).sub (.lin m.v.delta)).mul (m.f * m.v.s))

lemma ap_jet (h : F.Good z) : Jet m.Ap z (F.ap z) :=
  ((((F.n.jet h.n).sub (F.t.jet h.t)).add (.lin m.α)).sub
    ((F.u.jet h.u).mul (m.e * m.u.s))).sub ((F.v.jet h.v).mul (m.f * m.v.s))

lemma am_indep {w : X} (h : F.Good z) (k : F.Good w) (y : X) :
    F.am z y + F.am (-z) y = F.am w y + F.am (-w) y := by
  have e := F.u.d_pair h.u y
  have r := F.u.d_pair k.u y
  have a := F.v.d_pair h.v y
  have b := F.v.d_pair k.v y
  simp only [am]
  linear_combination (F.n.d_pair h.n y) - (F.n.d_pair k.n y) - (F.t.d_pair h.t y) +
    (F.t.d_pair k.t y) - m.e * m.u.s * (e-r) - m.f * m.v.s * (a-b)

lemma am_ap_cross (h : F.Good z) (y : X) : F.ap z y - F.am (-z) (-y) = m.L y := by
  have j : Jet (fun x => m.Ap x - m.Am (-x)) z (fun y => F.ap z y - F.am (-z) (-y)) :=
    (F.ap_jet h).sub ((F.am_jet h.neg).comp_neg)
  rw [show (fun x => m.Ap x - m.Am (-x)) = (fun x => m.L x) from
    funext fun x => (m.L_cross x).symm] at j
  exact congrFun (j.unique (.lin m.L)) y

section Two
variable {a b : ℝ} (h : m.TwoInside a b)
variable {F : m.Field m.oddData.V}

lemma Good.zero_data (k : F.Good z) (e : m.TwoInside a b) :
    m.u.w z = 0 ∧ m.v.w z = 0 ∧ m.u.g z = 0 ∧ m.v.g z = 0 ∧
    0 ≤ m.T z ∧ 0 ≤ m.N z := by
  obtain ⟨p,q⟩ := (e.ker_iff z).mp k.mem
  obtain ⟨r,s,t,l⟩ := e.vanish z p q
  exact ⟨p,q,r,s,m.kernel_nonneg z t l⟩

include h

lemma p_nonneg (k : F.Good z) (y : X) : 0 ≤ F.t.loss z y :=
  F.t.loss_nonneg (k.zero_data h).2.2.2.2.1 y

lemma q_nonneg (k : F.Good z) (y : X) : 0 ≤ F.n.loss z y :=
  F.n.loss_nonneg (k.zero_data h).2.2.2.2.2 y

lemma total_nonneg (k : F.Good z) (y : X) : 0 ≤ F.total z y :=
  by exact add_nonneg (p_nonneg h k y) (q_nonneg h k y)

lemma two_balance (k : F.Good z) (y : X) :
    F.total z y = m.D y + m.u.step y (F.u.d z y) + m.v.step y (F.v.d z y) := by
  obtain ⟨p,q,r,s,_⟩ := k.zero_data h
  have e : Jet (fun x => m.p x + m.q x) z (F.total z) :=
    (F.t.loss_jet k.t).add (F.n.loss_jet k.n)
  rw [funext m.balance] at e
  exact congrFun (e.unique (((Jet.lin m.D).add
    (PairGate.jetGap (F.u.jet k.u) r p)).add (PairGate.jetGap (F.v.jet k.v) s q))) y

lemma two_minus (k : F.Good z) (y : X) : peakJet z y =
    F.am z y + m.u.s * rel (F.u.d z y - m.u.delta y) +
      m.v.s * rel (F.v.d z y - m.v.delta y) + F.n.loss z y := by
  obtain ⟨p,q,r,s,_⟩ := k.zero_data h
  have e := Jet.peak5 z
  rw [show peak5 = _ from funext m.minus] at e
  exact congrFun (e.unique ((((F.am_jet k).add
    (PairGate.jetMinus (F.u.jet k.u) r p)).add
      (PairGate.jetMinus (F.v.jet k.v) s q)).add (F.n.loss_jet k.n))) y

lemma two_plus (k : F.Good z) (y : X) : peakJet z y =
    F.ap z y + m.u.s * rel (F.u.d z y) + m.v.s * rel (F.v.d z y) - F.t.loss z y := by
  obtain ⟨_,_,r,s,_⟩ := k.zero_data h
  have e := Jet.peak5 z
  rw [show peak5 = _ from funext m.plus] at e
  exact congrFun (e.unique ((((F.ap_jet k).add
    (((F.u.jet k.u).rel_of_zero r).mul m.u.s)).add
      (((F.v.jet k.v).rel_of_zero s).mul m.v.s)).sub (F.t.loss_jet k.t))) y

lemma two_cross (k : F.Good z) (y : X) : peakJet z y - peakJet (-z) (-y) - m.L y +
    F.t.loss z y + F.n.loss (-z) (-y) =
    m.u.s * (rel (F.u.d z y) - rel (F.u.d z y - m.u.b y)) +
    m.v.s * (rel (F.v.d z y) - rel (F.v.d z y - m.v.b y)) := by
  have e {u : PairGate} (p : Profile m.oddData.V u.g) (hp : GeneralPoint m.oddData.V p.S z) :
      p.d (-z) (-y) - u.delta (-y) = p.d z y - u.b y := by
    rw [PairGate.b, LinearMap.sub_apply, Gate.b_apply, map_neg]
    linarith only [p.d_cross hp y]
  rw [two_plus h k, two_minus h k.neg, e F.u k.u, e F.v k.v, ← F.am_ap_cross k]
  ring

end Two
end Twin.Field
end MaxFive
end
end

/- Ramp -/
section
noncomputable section

namespace MaxFive
namespace Ramp

def gate (x : ℝ) := rel (x+1/2) - rel (x-1/2)

lemma below {x : ℝ} (h : x ≤ -1/2) : gate x = 0 := by
  rw [gate, rel_of_nonpos (by linarith : x+1/2 ≤ 0),
    rel_of_nonpos (by linarith : x-1/2 ≤ 0), sub_zero]

lemma above {x : ℝ} (h : 1/2 ≤ x) : gate x = 1 := by
  rw [gate, rel_of_nonneg (by linarith : 0 ≤ x+1/2),
    rel_of_nonneg (by linarith : 0 ≤ x-1/2)]
  ring

lemma center {x : ℝ} (h : -1/2 ≤ x) (k : x ≤ 1/2) : gate x = x + 1/2 := by
  rw [gate, rel_of_nonneg (by linarith : 0 ≤ x+1/2),
    rel_of_nonpos (by linarith : x-1/2 ≤ 0), sub_zero]

lemma clamp (x : ℝ) : gate x = max 0 (min 1 (x+1/2)) := by
  rcases le_or_gt x (-1/2) with h|h
  · rw [below h, min_eq_right (by linarith : x+1/2 ≤ 1), max_eq_left (by linarith)]
  rcases le_or_gt x (1/2) with k|k
  · rw [center h.le k,min_eq_right (by linarith : x+1/2 ≤ 1),max_eq_right (by linarith)]
  rw [above k.le, min_eq_left (by linarith : 1 ≤ x+1/2), max_eq_right zero_le_one]

lemma mono : Monotone gate := by
  intro x y h
  rw [clamp,clamp]
  exact max_le_max le_rfl (min_le_min le_rfl (add_le_add_left h _))

lemma nonneg (x : ℝ) : 0 ≤ gate x := by rw [clamp]; exact le_max_left _ _

lemma bound (x : ℝ) : gate x ≤ 1 := by
  rw [clamp]
  exact max_le zero_le_one (min_le_left _ _)

lemma avg {x y : ℝ} (e : gate x = gate y) : gate x = gate ((x+y)/2) := by
  rcases le_total x y with h|h
  · exact le_antisymm (mono (by linarith)) ((mono (by linarith : (x+y)/2 ≤ y)).trans_eq e.symm)
  exact le_antisymm (e.trans_le (mono (by linarith))) (mono (by linarith))

lemma positive {x a : ℝ} (ha : 0 < a) (h : a ≤ gate x) :
    gate x - a = min (1-a) (x+1/2-a) := by
  have k : -1/2 < x := lt_of_not_ge fun r => ha.not_ge (h.trans_eq (below r))
  rw [clamp,max_eq_right (le_min zero_le_one (by linarith : 0 ≤ x+1/2))]
  rcases le_total (x+1/2) 1 with l|l
  · rw [min_eq_right l, min_eq_right (by linarith : x+1/2-a ≤ 1-a)]
  rw [min_eq_left l, min_eq_left (by linarith : 1-a ≤ x+1/2-a)]

lemma interior {x a : ℝ} (ha : a < 1) (h : gate x ≤ a) :
    a - gate x = min a (a - x - 1/2) := by
  have k : x < 1/2 := lt_of_not_ge fun r => ha.not_ge ((above r).symm.trans_le h)
  rw [clamp,min_eq_right (by linarith : x+1/2 ≤ 1)]
  rcases le_total 0 (x+1/2) with l|l
  · rw [max_eq_right l,min_eq_right (by linarith : a-x-1/2 ≤ a)]
    ring
  rw [max_eq_left l,min_eq_left (by linarith : a ≤ a-x-1/2), sub_zero]

lemma neg (x : ℝ) : gate (-x) = 1 - gate x := by
  rw [gate,gate, show -x + 1/2 = -(x-1/2) by ring, show -x-1/2 = -(x+1/2) by ring]
  linarith only [rel_sub_neg (x+1/2),rel_sub_neg (x-1/2)]

lemma flat {x y l : ℝ} (h : min l x = min l y) (k : min l x < l) : x = y := by
  have a : x < l := lt_of_not_ge fun he => k.ne (min_eq_left he)
  have b : y < l := lt_of_not_ge fun he => k.ne (h.trans (min_eq_left he))
  rwa [min_eq_right a.le,min_eq_right b.le] at h

lemma pair_mono {a b : ℝ} (x : ℝ) (h : |a| ≤ |b|) :
    rel (x+a) + rel (x-a) ≤ rel (x+b) + rel (x-b) := by
  have u := le_rel (x+b)
  have v := le_rel (x-b)
  have p := rel_nonneg (x+b)
  have q := rel_nonneg (x-b)
  have l := (abs_le.mp h).1
  have r := (abs_le.mp h).2
  rcases le_total (x+a) 0 with f|f <;> rcases le_total (x-a) 0 with g|g
  · rw [rel_of_nonpos f,rel_of_nonpos g]
    linarith only [p,q]
  · rw [rel_of_nonpos f,rel_of_nonneg g]
    rcases le_total 0 b with e|e
    · rw [abs_of_nonneg e] at l
      linarith only [l,u,q]
    rw [abs_of_nonpos e] at l
    linarith only [l,p,v]
  · rw [rel_of_nonneg f,rel_of_nonpos g]
    rcases le_total 0 b with e|e
    · rw [abs_of_nonneg e] at r
      linarith only [r,u,q]
    rw [abs_of_nonpos e] at r
    linarith only [r,p,v]
  rw [rel_of_nonneg f,rel_of_nonneg g]
  linarith only [u,v]

end Ramp

namespace PairGate
variable (u : PairGate) {y : X}

theorem step_one (hw : u.w y = 1) (l : ℝ) :
    u.step y l = Ramp.gate (l-u.delta y / 2) := by
  rw [u.w_apply] at hw
  rw [step, Ramp.gate]
  rcases u.sign with s|s
  · rw [s,one_mul] at hw
    rw [s,one_mul,one_mul,hw,show l-1/2+1/2=l by ring,show l-1/2-1/2=l-1 by ring]
  · rw [s,neg_one_mul] at hw
    have e : u.delta y = -1 := by linarith only [hw]
    rw [s,neg_one_mul,neg_one_mul,e,show l- -1/2+1/2=l- -1 by ring,
      show l- -1/2-1/2=l by ring]
    ring

theorem step_neg (hw : u.w y = 1) (l : ℝ) :
    u.step (-y) l = -Ramp.gate (l+u.delta y / 2) := by
  rw [u.w_apply] at hw
  rw [step, Ramp.gate,map_neg]
  rcases u.sign with s|s
  · rw [s,one_mul] at hw
    rw [s,one_mul,one_mul,hw,show l+1/2+1/2=l- -1 by ring,show l+1/2-1/2=l by ring]
    ring
  · rw [s,neg_one_mul] at hw
    have e : u.delta y = -1 := by linarith only [hw]
    rw [s,neg_one_mul,neg_one_mul,e,show l+ -1/2+1/2=l by ring,
      show l+ -1/2-1/2=l-1 by ring,neg_neg]
    ring

end PairGate
end MaxFive
end
end

/- TwoSignal -/
section
noncomputable section
namespace MaxFive.Twin

/-- A choice of the common kernel stable under reordering the two gates. -/
structure Plane (m : Twin) (a b : ℝ) (W : Submodule ℝ X) : Prop extends m.TwoInside a b where
  kernel : W = m.oddData.V

structure PeakPair (z : X) (P : Form X) : Prop where
  total : ∀ y, peakJet z y + peakJet (-z) y = P y
  opposite : ∀ y, peakJet z y - peakJet (-z) (-y) = P y

theorem PeakPair.neg {z : X} {P : Form X} (e : PeakPair z P) : PeakPair (-z) P := by
  constructor
  · intro y
    rw [neg_neg,add_comm,e.total]
  · intro y
    rw [neg_neg]
    have h := e.opposite (-y)
    rw [map_neg,neg_neg] at h
    linarith only [h]

variable {m : Twin} {a b : ℝ} {W : Submodule ℝ X} {F : m.Field W} {z v : X}

lemma swap_V (m : Twin) : m.swap.oddData.V = m.oddData.V := by
  ext x
  rw [OddData.mem_V,OddData.mem_V,and_comm]
  rfl

theorem Plane.swap (h : Plane m a b W) : Plane m.swap b a W :=
  ⟨⟨h.toRectangle.swap,h.right,h.left,h.right_lt,h.left_lt⟩,h.kernel.trans m.swap_V.symm⟩

namespace Plane
variable (h : Plane m a b W)
include h

lemma data (k : F.Good z) :
    m.u.w z = 0 ∧ m.v.w z = 0 ∧ m.u.g z = 0 ∧ m.v.g z = 0 ∧
    0 ≤ m.T z ∧ 0 ≤ m.N z := by
  obtain ⟨H,rfl⟩ := h
  exact k.zero_data H

lemma p_nonneg (k : F.Good z) (y : X) : 0 ≤ F.t.loss z y :=
  F.t.loss_nonneg (h.data k).2.2.2.2.1 y

lemma q_nonneg (k : F.Good z) (y : X) : 0 ≤ F.n.loss z y :=
  F.n.loss_nonneg (h.data k).2.2.2.2.2 y

lemma total_nonneg (k : F.Good z) (y : X) : 0 ≤ F.total z y :=
  by exact add_nonneg (h.p_nonneg k y) (h.q_nonneg k y)

lemma zero_total (k : F.Good z) {y : X} (e : F.total z y = 0) :
    F.t.loss z y = 0 ∧ F.n.loss z y = 0 := by
  rw [Field.total] at e
  constructor <;> linarith only [e,h.p_nonneg k y,h.q_nonneg k y]

lemma balance_jet (k : F.Good z) (y : X) :
    F.total z y = m.D y + m.u.step y (F.u.d z y) + m.v.step y (F.v.d z y) := by
  obtain ⟨H,rfl⟩ := h
  exact Field.two_balance H k y

lemma minus_jet (k : F.Good z) (y : X) :
    peakJet z y = F.am z y + m.u.s * rel (F.u.d z y - m.u.delta y) +
      m.v.s * rel (F.v.d z y - m.v.delta y) + F.n.loss z y := by
  obtain ⟨H,rfl⟩ := h
  exact Field.two_minus H k y

lemma cross_jet (k : F.Good z) (y : X) : peakJet z y - peakJet (-z) (-y) - m.L y +
    F.t.loss z y + F.n.loss (-z) (-y) =
    m.u.s * (rel (F.u.d z y) - rel (F.u.d z y - m.u.b y)) +
    m.v.s * (rel (F.v.d z y) - rel (F.v.d z y - m.v.b y)) := by
  obtain ⟨H,rfl⟩ := h
  exact Field.two_cross H k y

lemma axis_loss {y : X} (k : F.Good z) (u : m.u.w y = 1) (v : m.v.w y = 0) :
    F.total z y = min (1-a) (F.u.K y + F.u.P y + F.u.Q z y - m.u.delta y / 2 + 1/2 - a) ∧
    F.total z (-y) = min a (a - (F.u.K y - F.u.P y - F.u.Q z y + m.u.delta y / 2) - 1/2) := by
  have r := h.balance_jet k y
  have s := h.balance_jet k (-y)
  rw [h.d, LinearMap.neg_apply, LinearMap.add_apply,
    LinearMap.smul_apply, LinearMap.smul_apply, smul_eq_mul, smul_eq_mul,
    u, v, mul_one, mul_zero,add_zero,PairGate.step_zero v,m.u.step_one u,add_zero,
    neg_add_eq_sub,Profile.d] at r
  rw [map_neg,h.d, LinearMap.neg_apply, LinearMap.add_apply,
    LinearMap.smul_apply, LinearMap.smul_apply, smul_eq_mul, smul_eq_mul,
    u,v,mul_one,mul_zero,add_zero,neg_neg,
    PairGate.step_zero (u := m.v) (by rw [map_neg,v,neg_zero]),
    m.u.step_neg u, add_zero, ← sub_eq_add_neg, F.u.d_neg] at s
  constructor
  · rw [r, Ramp.positive h.left (sub_nonneg.mp ((h.total_nonneg k y).trans_eq r))]
  · rw [s, Ramp.interior h.left_lt (sub_nonneg.mp ((h.total_nonneg k (-y)).trans_eq s))]

lemma cross_constant {P : Form X} (k : F.Good z) (j : PeakPair z P)
    (pt : 0 < m.T z) (pn : 0 < m.N (-z)) (y : X) (u : m.u.b y = 1) (w : m.v.b y = 0) :
    P y - m.L y = m.u.s * Ramp.gate (F.u.K y) := by
  have r := h.cross_jet k y
  have s := h.cross_jet k (-y)
  rw [j.opposite, F.t.loss_zero pt, F.n.loss_zero pn, u,w,sub_zero,sub_self,
    mul_zero,add_zero,add_zero,add_zero] at r
  rw [j.opposite, F.t.loss_zero pt, F.n.loss_zero pn, map_neg, map_neg, map_neg, map_neg,
    u,w,neg_zero,sub_zero,sub_self,mul_zero,add_zero,add_zero,add_zero] at s
  let A := F.u.d z y - 1/2
  let B := F.u.d z (-y) + 1/2
  have e : Ramp.gate A = rel (F.u.d z y) - rel (F.u.d z y - 1) := by
    unfold Ramp.gate A
    rw [sub_add_cancel,show F.u.d z y - 1/2 - 1/2 = F.u.d z y - 1 by ring]
  have d : Ramp.gate B = rel (F.u.d z (-y) - -1) - rel (F.u.d z (-y)) := by
    unfold Ramp.gate B
    rw [add_sub_cancel_right,show F.u.d z (-y) + 1/2 + 1/2 = F.u.d z (-y) - -1 by ring]
  rw [← e] at r
  have f : P y - m.L y = m.u.s * Ramp.gate B := by
    rw [d]
    linear_combination -s
  have ne : m.u.s ≠ 0 := by rcases m.u.sign with e|e <;> simp [e]
  have l := Ramp.avg (mul_left_cancel₀ ne (r.symm.trans f))
  have c : (A+B)/2 = F.u.K y := by
    unfold A B
    linarith only [F.u.d_sum z y]
  rw [c] at l
  rw [r,l]

end Plane
end MaxFive.Twin
end
end

/- TwoFlux -/
section
noncomputable section
namespace MaxFive.Twin

variable {m : Twin} {a b : ℝ} {W : Submodule ℝ X}
  {F : m.Field W} {y z w : X}

structure Test (F : m.Field W) (a b : ℝ) (y : X) : Prop extends Plane m a b W where
  one : m.u.w y = 1
  zero : m.v.w y = 0

namespace Test

def B (F : m.Field W) (y : X) : ℝ := F.u.P y - m.u.delta y / 2
def C (F : m.Field W) (a : ℝ) (y : X) : ℝ := F.u.K y + 1/2 - a

variable (h : Test F a b y)
include h

lemma pos (k : F.Good z) :
    F.total z y = min (1-a) (B F y + C F a y + F.u.Q z y) := by
  rw [(h.axis_loss k h.one h.zero).1, B, C]
  congr 1
  ring

lemma neg (k : F.Good z) :
    F.total z (-y) = min a (B F y - C F a y + F.u.Q z y) := by
  rw [(h.axis_loss k h.one h.zero).2, B, C]
  congr 1
  ring

lemma bounds (k : F.Good z) :
    F.total z y ≤ 1-a ∧ F.total z (-y) ≤ a := by
  rw [h.pos k, h.neg k]
  exact ⟨min_le_left _ _,min_le_left _ _⟩

lemma low (k : F.Good z) :
    0 ≤ B F y + C F a y + F.u.Q z y ∧ 0 ≤ B F y - C F a y + F.u.Q z y := by
  have p := h.total_nonneg k y
  have q := h.total_nonneg k (-y)
  rw [h.pos k] at p
  rw [h.neg k] at q
  exact ⟨(le_min_iff.mp p).2, (le_min_iff.mp q).2⟩

lemma mono (k : F.Good z) (l : F.Good w) (e : F.u.Q z y ≤ F.u.Q w y) :
    F.total z y ≤ F.total w y ∧ F.total z (-y) ≤ F.total w (-y) := by
  rw [h.pos k,h.pos l,h.neg k,h.neg l]
  exact ⟨min_le_min le_rfl (add_le_add_right e _),min_le_min le_rfl (add_le_add_right e _)⟩

lemma congr (k : F.Good z) (l : F.Good w) (e : F.u.Q z y = F.u.Q w y) :
    F.total z y = F.total w y ∧ F.total z (-y) = F.total w (-y) := by
  rw [h.pos k,h.pos l,h.neg k,h.neg l,e]
  exact ⟨rfl,rfl⟩

lemma strict (k : F.Good z) (l : F.Good w) (e : F.u.Q z y < F.u.Q w y) :
    0 < F.total w y ∧ 0 < F.total w (-y) := by
  obtain ⟨p,q⟩ := h.low k
  rw [h.pos l,h.neg l]
  exact ⟨lt_min (sub_pos.mpr h.left_lt) (by linarith only [p,e]),
    lt_min h.left (by linarith only [q,e])⟩

lemma flat (k : F.Good z) (l : F.Good w)
    (e : F.total z y = F.total w y ∧ F.total z (-y) = F.total w (-y)) :
    F.u.Q z y = F.u.Q w y ∨ F.total z y = 1-a ∧ F.total z (-y) = a := by
  obtain ⟨p,q⟩ := h.bounds k
  rcases p.eq_or_lt with r|r
  · rcases q.eq_or_lt with s|s
    · exact .inr ⟨r,s⟩
    · have d := e.2
      rw [h.neg k,h.neg l] at d
      rw [h.neg k] at s
      exact .inl (add_left_cancel (Ramp.flat d s))
  · have d := e.1
    rw [h.pos k,h.pos l] at d
    rw [h.pos k] at r
    exact .inl (add_left_cancel (Ramp.flat d r))

lemma pin (k : F.Good z) (r : F.total z y = 0) (s : F.total z (-y) = 0) :
    F.u.Q z y = -B F y ∧ C F a y = 0 := by
  rw [h.pos k] at r
  rw [h.neg k] at s
  have p : B F y + C F a y + F.u.Q z y = 0 :=
    (min_eq_iff.mp r).resolve_left (fun d => (sub_pos.mpr h.left_lt).ne' d.1) |>.1
  have q : B F y - C F a y + F.u.Q z y = 0 :=
    (min_eq_iff.mp s).resolve_left (fun d => h.left.ne' d.1) |>.1
  constructor <;> linarith only [p,q]

lemma dry (k : F.Good z) (t : 0 < m.T z) (n : 0 < m.N z) :
    F.u.Q z y = -B F y ∧ C F a y = 0 := by
  apply h.pin k <;> rw [Field.total,F.t.loss_zero t,F.n.loss_zero n,add_zero]

lemma paired_dry (k : F.Good z) (t : 0 < m.T z) (n : 0 < m.N z) :
    F.total (-z) y = min (1-a) (2*B F y) ∧
    F.total (-z) (-y) = min a (2*B F y) := by
  obtain ⟨d,e⟩ := h.dry k t n
  rw [h.pos k.neg,h.neg k.neg,F.u.Q_neg k.u,d,e]
  constructor <;> congr 1 <;> ring

lemma force_zero (k : F.Good z) (e : B F y = 0) :
    F.u.Q z y = 0 ∧ F.total z y = 0 ∧ F.total z (-y) = 0 := by
  have r := h.low k
  have s := h.low k.neg
  rw [e] at r
  rw [e,F.u.Q_neg k.u] at s
  have l : F.u.Q z y = 0 := by linarith only [r.1,r.2,s.1,s.2]
  have d : C F a y = 0 := by linarith only [r.1,r.2,l]
  rw [h.pos k,h.neg k,e,d,l,sub_zero,add_zero,add_zero, min_eq_right h.left.le,
    min_eq_right (sub_nonneg.mpr h.left_lt.le)]
  simp

lemma equal_losses (k : F.Good z) (l : F.Good w)
    (tz : m.T z = 0) (tw : m.T w = 0) (nz : 0 < m.N z) (nw : 0 < m.N w) :
    F.total z y = F.total w y ∧ F.total z (-y) = F.total w (-y) := by
  have aux (v u : X) (p : F.Good v) (q : F.Good u) (tv : m.T v = 0)
      (nv : 0 < m.N v) (nu : 0 < m.N u) (e : F.u.Q v y < F.u.Q u y) :
      F.total v y = F.total u y ∧ F.total v (-y) = F.total u (-y) := by
    have a := h.strict p q e
    have r := h.mono p q e.le
    have g := F.t.loss_pair_min tv y
    simp only [Field.total,F.n.loss_zero nu,F.n.loss_zero nv,add_zero] at a r ⊢
    have b := F.t.loss_pair_eq (h.data q).2.2.2.2.1 a.1 a.2
    constructor <;> linarith only [g,b,r.1,r.2]
  rcases lt_trichotomy (F.u.Q z y) (F.u.Q w y) with e|e|e
  · exact aux z w k l tz nz nw e
  · exact h.congr k l e
  · obtain ⟨p,q⟩ := aux w z l k tw nw nz e
    exact ⟨p.symm,q.symm⟩

end Test
end MaxFive.Twin
end
end

/- TwoCompare -/
section
noncomputable section
namespace MaxFive.Twin

variable {m : Twin} {a b : ℝ} {W : Submodule ℝ X}
  {F : m.Field W} {y z w : X} {P Q : Form X}

def gates (g : PairGate) (p : Profile W g.g) (z y : X) : ℝ :=
  rel (p.d z y - g.delta y) + rel (p.d (-z) y - g.delta y)

lemma gates_pair {g : PairGate} {p : Profile W g.g}
    (k : GeneralPoint W p.S z) (y : X) :
    gates g p z y = rel (p.K y + p.P y - g.delta y + p.Q z y) +
      rel (p.K y + p.P y - g.delta y - p.Q z y) := by
  rw [gates,Profile.d,Profile.d,p.Q_neg k]
  congr 2 <;> ring

lemma gates_mono {g : PairGate} {p : Profile W g.g}
    (k : GeneralPoint W p.S z) (l : GeneralPoint W p.S w)
    (e : |p.Q z y| ≤ |p.Q w y|) : gates g p z y ≤ gates g p w y := by
  rw [gates_pair k,gates_pair l]
  exact Ramp.pair_mono _ e

lemma gates_congr {g : PairGate} {p : Profile W g.g}
    (k : GeneralPoint W p.S z) (l : GeneralPoint W p.S w)
    (e : p.Q z y = p.Q w y) : gates g p z y = gates g p w y := by
  rw [gates_pair k,gates_pair l,e]

def Clear (F : m.Field W) (z y : X) := F.n.loss z y = 0 ∧ F.n.loss z (-y) = 0

lemma clear_of_pos (F : m.Field W) (n : 0 < m.N z) (y : X) : Clear F z y :=
  ⟨F.n.loss_zero n y,F.n.loss_zero n (-y)⟩

namespace Plane
variable (h : Plane m a b W)
include h

lemma sum_pair (k : F.Good z) (p : PeakPair z P)
    (e : F.n.loss z y = 0) (r : F.n.loss (-z) y = 0) :
    P y = F.am z y + F.am (-z) y + m.u.s * gates m.u F.u z y +
      m.v.s * gates m.v F.v z y := by
  rw [← p.total,h.minus_jet k,h.minus_jet k.neg,e,r,gates,gates]
  ring

lemma pair_change (k : F.Good z) (l : F.Good w) (p : PeakPair z P) (q : PeakPair w Q)
    (e : F.n.loss z y = 0) (r : F.n.loss (-z) y = 0)
    (f : F.n.loss w y = 0) (s : F.n.loss (-w) y = 0)
    (j : gates m.u F.u z y = gates m.u F.u w y) :
    P y - Q y = m.v.s * (gates m.v F.v z y - gates m.v F.v w y) := by
  rw [h.sum_pair k p e r,h.sum_pair l q f s,F.am_indep k l,j]
  ring

theorem compare (k : F.Good z) (l : F.Good w) (p : PeakPair z P) (q : PeakPair w Q)
    (e : Clear F z y) (r : Clear F (-z) y) (f : Clear F w y) (s : Clear F (-w) y)
    (j : gates m.u F.u z y = gates m.u F.u w y)
    (i : gates m.u F.u z (-y) = gates m.u F.u w (-y)) :
    P y = Q y := by
  have u := h.pair_change k l p q e.1 r.1 f.1 s.1 j
  have v := h.pair_change k l p q e.2 r.2 f.2 s.2 i
  rw [map_neg,map_neg] at v
  rcases le_total |F.v.Q z y| |F.v.Q w y| with d|d
  · have c := gates_mono k.v l.v d
    have d' : |F.v.Q z (-y)| ≤ |F.v.Q w (-y)| := by rwa [map_neg,map_neg,abs_neg,abs_neg]
    have c' := gates_mono k.v l.v d'
    rcases m.v.sign with t|t <;> rw [t] at u v <;> linarith only [u,v,c,c']
  have c := gates_mono l.v k.v d
  have d' : |F.v.Q w (-y)| ≤ |F.v.Q z (-y)| := by rwa [map_neg,map_neg,abs_neg,abs_neg]
  have c' := gates_mono l.v k.v d'
  rcases m.v.sign with t|t <;> rw [t] at u v <;> linarith only [u,v,c,c']

lemma compare_eq (k : F.Good z) (l : F.Good w) (p : PeakPair z P) (q : PeakPair w Q)
    (e : Clear F z y) (r : Clear F (-z) y) (f : Clear F w y) (s : Clear F (-w) y)
    (j : F.u.Q z y = F.u.Q w y) :
    P y = Q y := by
  refine h.compare k l p q e r f s (gates_congr k.u l.u j) (gates_congr k.u l.u ?_)
  rw [map_neg,map_neg,j]

end Plane

end MaxFive.Twin
end
end

/- ParSignSlope -/
section
noncomputable section
open Filter
open scoped Topology
namespace MaxFive

namespace ParSign

private lemma comparison {x y d : ℝ} (h : x < y) (hd : 0 < d) :
    rel x - rel y ≤ rel (x-d) - rel (y-d) ∧
    (rel x - rel y = rel (x-d) - rel (y-d) → rel x - rel y = 0 ∨ rel x - rel y = x-y) := by
  rcases le_or_gt y 0 with hy|hy
  · rw [rel_of_nonpos hy,rel_of_nonpos (h.le.trans hy),
      rel_of_nonpos (by linarith only [hy,hd] : y-d ≤ 0),
      rel_of_nonpos (by linarith only [h,hy,hd] : x-d ≤ 0)]
    exact ⟨le_rfl,fun _ => .inl (sub_self _)⟩
  rcases le_or_gt 0 x with hx|hx
  · rw [rel_of_nonneg hx,rel_of_nonneg hy.le]
    refine ⟨?_,fun _ => .inr rfl⟩
    rcases le_total (y-d) 0 with hh|hh
    · rw [rel_of_nonpos hh]
      linarith only [h,rel_nonneg (x-d)]
    rw [rel_of_nonneg hh]
    linarith only [le_rel (x-d)]
  have hn : rel x - rel y < rel (x-d) - rel (y-d) := by
    rw [rel_of_nonpos hx.le,rel_of_nonneg hy.le,
      rel_of_nonpos (by linarith only [hx,hd] : x-d ≤ 0)]
    rcases le_total (y-d) 0 with hh|hh
    · rw [rel_of_nonpos hh]
      linarith only [hy]
    rw [rel_of_nonneg hh]
    linarith only [hd]
  exact ⟨hn.le,fun e => (hn.ne e).elim⟩

def segment (x y : X) (t : ℝ) := (1-t) • x + t • y

def Joined (P : X → Prop) : Prop :=
  ∀ x y, P x → P y → ∀ t ∈ Set.Icc (0 : ℝ) 1, P (segment x y t)

lemma segment_cont (x y : X) : Continuous (segment x y) :=
  ((continuous_const.sub continuous_id).smul continuous_const).add
    (continuous_id.smul continuous_const)

lemma segment_pos (l : Form X) {x y : X} (hx : 0 < l x) (hy : 0 < l y)
    {t : ℝ} (ht : t ∈ Set.Icc (0 : ℝ) 1) : 0 < l (segment x y t) := by
  rw [segment,map_add,map_smul,map_smul,smul_eq_mul,smul_eq_mul]
  rcases lt_or_eq_of_le ht.1 with h|h
  · exact add_pos_of_nonneg_of_pos (mul_nonneg (sub_nonneg.mpr ht.2) hx.le) (mul_pos h hy)
  · rw [← h,sub_zero,one_mul,zero_mul,add_zero]
    exact hx

lemma segment_neg (l : Form X) {x y : X} (hx : l x < 0) (hy : l y < 0)
    {t : ℝ} (ht : t ∈ Set.Icc (0 : ℝ) 1) : l (segment x y t) < 0 :=
  neg_pos.mp (segment_pos (-l) (x := x) (y := y) (neg_pos.mpr hx) (neg_pos.mpr hy) ht)

lemma segment_zero (l : Form X) {x y : X} (hx : l x = 0) (hy : l y = 0)
    {t : ℝ} : l (segment x y t) = 0 := by simp [segment,hx,hy]

lemma two_values {P : X → Prop} {f : X → ℝ} {l : Form X}
    (hj : Joined P) (hf : Continuous f) (hn : ∀ x, P x → l x < 0)
    (he : ∀ x, P x → f x = 0 ∨ f x = l x) :
    (∀ x, P x → f x = 0) ∨ (∀ x, P x → f x = l x) := by
  by_cases h : ∀ x, P x → f x = 0
  · exact .inl h
  right
  push Not at h
  obtain ⟨x,hx,hx'⟩ := h
  have hfx := (he x hx).resolve_left hx'
  intro y hy
  apply (he y hy).resolve_left
  intro hfy
  let g := fun t => 2*f (segment x y t) - l (segment x y t)
  have hc : Continuous g := (continuous_const.mul (hf.comp (segment_cont x y))).sub
    (l.continuous_of_finiteDimensional.comp (segment_cont x y))
  have g₀ : g 0 ≤ 0 := by
    simp only [g,segment,sub_zero,one_smul,zero_smul,add_zero,hfx]
    linarith only [hn x hx]
  have g₁ : 0 ≤ g 1 := by
    simp only [g,segment,sub_self,one_smul,zero_smul,zero_add,hfy]
    linarith only [hn y hy]
  obtain ⟨t,ht,hg⟩ := intermediate_value_Icc zero_le_one hc.continuousOn
    (show (0 : ℝ) ∈ Set.Icc (g 0) (g 1) from ⟨g₀,g₁⟩)
  have hz := hj x y hx hy t ht
  dsimp [g] at hg
  rcases he _ hz with h'|h' <;> linarith only [h',hg,hn _ hz]

end ParSign

namespace PairGate
open ParSign
variable (u : PairGate)

def crossing (x : X) := rel (u.g x) - rel (u.minus.g (-x))

lemma crossing_cont : Continuous u.crossing :=
  (continuous_const.max u.sh.cont).sub
    (continuous_const.max (u.minus.sh.cont.comp continuous_neg))

lemma crossing_of_zero {x : X} (h : u.b x = 0) : u.crossing x = 0 := by
  rw [u.b_apply,sub_eq_zero] at h
  rw [crossing,h,sub_self]

lemma crossing_eq (x : X) :
    u.val x - u.minus.val (-x) = u.s * u.crossing x := by
  rw [Gate.val,Gate.val,crossing,mul_sub]
  rfl

lemma crossing_pair (x : X) : u.gap x + u.gap (-x) =
    u.s * (u.crossing x - (rel (u.g x - u.delta x) - rel (u.minus.g (-x) - u.delta x))) := by
  have e : u.minus.g (-x) - u.delta x = u.g (-x) := by
    change u.g (-x) - u.delta (-x) - u.delta x = _
    rw [map_neg]
    ring
  have k : u.g x - u.delta x = u.minus.g x := rfl
  rw [e,k,PairGate.gap,PairGate.gap,Gate.val,Gate.val,Gate.val,Gate.val,crossing]
  change u.s * _ - u.s * _ + (u.s * _ - u.s * _) = _
  ring

lemma opposite {x : X} (hw : 0 < u.w x) (hb : u.b x < 0) :
    u.gap x + u.gap (-x) ≤ 0 ∧
    (u.gap x + u.gap (-x) = 0 → u.crossing x = 0 ∨ u.crossing x = u.b x) := by
  rw [u.w_apply] at hw
  rw [u.b_apply] at hb
  have hxy := sub_neg.mp hb
  rw [u.crossing_pair,u.b_apply,crossing]
  rcases u.sign with h|h
  · rw [h,one_mul] at hw ⊢
    obtain ⟨ha,hb⟩ := ParSign.comparison hxy hw
    exact ⟨sub_nonpos.mpr ha,fun e => hb (sub_eq_zero.mp e)⟩
  rw [h,neg_one_mul] at hw ⊢
  have hh : u.g x - u.delta x < u.minus.g (-x) - u.delta x := sub_lt_sub_right hxy _
  obtain ⟨ha,hb⟩ := ParSign.comparison hh hw
  rw [sub_neg_eq_add,sub_neg_eq_add,sub_add_cancel,sub_add_cancel] at ha hb
  refine ⟨by linarith only [ha],fun e => ?_⟩
  have he := sub_eq_zero.mp (neg_eq_zero.mp e)
  rw [he]
  simpa only [sub_sub_sub_cancel_right] using hb he.symm

def FixedOrOpposite (P : X → Prop) : Prop :=
  (∀ x, P x → u.b x = 0) ∨ (∀ x, P x → 0 < u.w x ∧ u.b x < 0)

lemma gap_pair_nonpos {P : X → Prop} (hm : u.FixedOrOpposite P) {x : X} (hx : P x) :
    u.gap x + u.gap (-x) ≤ 0 := by
  rcases hm with h|h
  · have e : u.g x = u.minus.g (-x) := sub_eq_zero.mp ((u.b_apply x).symm.trans (h x hx))
    rw [u.crossing_pair,u.crossing_of_zero (h x hx),e,sub_self,sub_self,mul_zero]
  · exact (u.opposite (h x hx).1 (h x hx).2).1

lemma cross_form {P : X → Prop} (hj : Joined P) (hm : u.FixedOrOpposite P)
    (he : ∀ x, P x → u.gap x + u.gap (-x) = 0) :
    ∃ L : Form X, L unit5 = 0 ∧ ∀ x, P x → u.val x - u.minus.val (-x) = L x := by
  have ho : (∀ x, P x → u.crossing x = 0) ∨ (∀ x, P x → u.crossing x = u.b x) := by
    rcases hm with h|h
    · exact .inl fun x hx => u.crossing_of_zero (h x hx)
    exact two_values hj u.crossing_cont (fun x hx => (h x hx).2)
      (fun x hx => (u.opposite (h x hx).1 (h x hx).2).2 (he x hx))
  rcases ho with h|h
  · exact ⟨0,rfl,fun x hx => by rw [u.crossing_eq,h x hx,mul_zero,LinearMap.zero_apply]⟩
  exact ⟨u.signedB,u.signedB_unit,fun x hx => by rw [u.crossing_eq,h x hx,u.signedB_apply]⟩

end PairGate

namespace Twin
open ParSign
variable (m : Twin)

lemma pair_saturation {P : X → Prop} (hu : m.u.FixedOrOpposite P) (hv : m.v.FixedOrOpposite P)
    {x : X} (hx : P x) : m.p x = 0 ∧ m.q (-x) = 0 ∧
      m.u.gap x + m.u.gap (-x) = 0 ∧ m.v.gap x + m.v.gap (-x) = 0 := by
  have e := m.balance (-x)
  rw [map_neg] at e
  have f := m.balance x
  have h₁ := m.u.gap_pair_nonpos hu hx
  have h₂ := m.v.gap_pair_nonpos hv hx
  refine ⟨?_,?_,?_,?_⟩ <;> linarith only [e,f,h₁,h₂,
    m.p_nonneg x,m.q_nonneg x,m.p_nonneg (-x),m.q_nonneg (-x)]

theorem saturation_form {P : X → Prop} (hj : Joined P)
    (hu : m.u.FixedOrOpposite P) (hv : m.v.FixedOrOpposite P) :
    ∃ L : Form X, L unit5 = 2 ∧ ∀ x, P x → peak5 x - peak5 (-x) = L x := by
  obtain ⟨u,eu,lu⟩ := m.u.cross_form hj hu (fun _ hx => (m.pair_saturation hu hv hx).2.2.1)
  obtain ⟨v,ev,lv⟩ := m.v.cross_form hj hv (fun _ hx => (m.pair_saturation hu hv hx).2.2.2)
  refine ⟨m.L + u + v,by simp [m.L_unit,eu,ev],fun x hx => ?_⟩
  obtain ⟨p,q,_⟩ := m.pair_saturation hu hv hx
  rw [LinearMap.add_apply,LinearMap.add_apply]
  have e := m.cross x
  rw [p,q,lu x hx,lv x hx] at e
  linarith only [e]

end Twin
end MaxFive
end
end

/- ParSignGeometry -/
section
noncomputable section
open Finset Filter Module
open scoped Topology
namespace MaxFive

namespace ParSign

def Middle (i : Fin 5) (x : X) := ∃ j k, x i < x j ∧ x k < x i

lemma middle_near {i : Fin 5} {x : X} (h : Middle i x) :
    ∀ᶠ y in 𝓝 x, Middle i y := by
  obtain ⟨j,k,hj,hk⟩ := h
  have a : ∀ᶠ y in 𝓝 x, y i < y j :=
    (continuous_apply i).continuousAt.eventually_lt (continuous_apply j).continuousAt hj
  have b : ∀ᶠ y in 𝓝 x, y k < y i :=
    (continuous_apply k).continuousAt.eventually_lt (continuous_apply i).continuousAt hk
  exact (a.and b).mono fun _ hy => ⟨j,k,hy⟩

lemma middle_neg {i : Fin 5} {x : X} (h : Middle i x) : Middle i (-x) := by
  obtain ⟨j,k,hj,hk⟩ := h
  exact ⟨k,j,neg_lt_neg hk,neg_lt_neg hj⟩

lemma middle_of_balanced {x : X} {i : Fin 5} (h : peak5 x = peak5 (-x))
    (hi : x i = 0) (hne : x ≠ 0) : Middle i x := by
  have hp : 0 < peak5 x := by
    by_contra! he
    apply hne
    funext j
    have hy := peak5_ge (-x) j
    rw [← h,Pi.neg_apply] at hy
    change x j = 0
    linarith only [peak5_ge x j,hy,he]
  obtain ⟨j,_,hj⟩ := exists_mem_eq_sup' univ_nonempty x
  obtain ⟨k,_,hk⟩ := exists_mem_eq_sup' univ_nonempty (-x)
  change peak5 x = x j at hj
  change peak5 (-x) = -x k at hk
  exact ⟨j,k,by linarith only [hp,hj,hi],by linarith only [hp,h,hk,hi]⟩

lemma middle_in_V (o : OddData) (i : Fin 5) :
    ∃ x ∈ o.V, Middle i x := by
  by_contra! h
  let H := (o.L.prod (LinearMap.proj i : Form X)).comp o.V.subtype
  have ker (x : o.V) (hx : H x = 0) : x = 0 := by
    have hl : o.L x = 0 := congrArg Prod.fst hx
    have hi : (x : X) i = 0 := congrArg Prod.snd hx
    have he := sub_eq_zero.mp ((o.odd_on_V x x.property).trans hl)
    apply Subtype.ext
    change (x : X) = 0
    exact by_contra fun hn => h x x.property (middle_of_balanced he hi hn)
  have inj : Function.Injective H := fun x y hxy =>
    sub_eq_zero.mp (ker (x-y) (by rw [map_sub,hxy,sub_self]))
  have hi := LinearMap.finrank_le_finrank_of_injective inj
  rw [o.finrank_V,finrank_prod,finrank_self] at hi
  omega

lemma inactive {x : X} {i : Fin 5} (h : Middle i x) {L : Form X}
    (hl : ∀ᶠ y in 𝓝 x, peak5 y - peak5 (-y) = L y) : L (e5 i) = 0 := by
  have j := ((Jet.peak5 x).sub (Jet.peak5 (-x)).comp_neg).congr
    (show (fun y => peak5 y - peak5 (-y)) =ᶠ[𝓝 x] (fun y => L y) from hl)
  have e := congrFun (j.unique (Jet.lin L)) (e5 i)
  obtain ⟨j,k,hj,hk⟩ := h
  obtain ⟨l,hl,el⟩ := peakJet_at x (e5 i)
  obtain ⟨r,hr,er⟩ := peakJet_at (-x) (-e5 i)
  have h₁ : l ≠ i := by
    rintro rfl
    exact hj.not_ge ((peak5_ge x j).trans_eq hl.symm)
  have h₂ : r ≠ i := by
    rintro rfl
    exact (neg_lt_neg hk).not_ge ((peak5_ge (-x) k).trans_eq hr.symm)
  change peakJet x (e5 i) - peakJet (-x) (-e5 i) = L (e5 i) at e
  rw [← e,el,er,e5_other h₁,Pi.neg_apply,e5_other h₂,neg_zero,sub_self]

theorem no_open_cone (o : OddData) {P : X → Prop} (L : Form X)
    (hL : L unit5 = 2) (h : ∀ x, P x → peak5 x - peak5 (-x) = L x)
    (ho : ∀ x, P x → ∀ᶠ z in 𝓝 x, P z)
    (hv : ∀ x ∈ o.V, ∃ z y : X, (z = x ∨ z = -x) ∧ ∀ t : ℝ, 0 < t → P (z + t • y)) :
    False := by
  have he (i : Fin 5) : L (e5 i) = 0 := by
    obtain ⟨x,hx,hi⟩ := middle_in_V o i
    obtain ⟨z,y,hz,hy⟩ := hv x hx
    have hm : Middle i z := by
      rcases hz with rfl|rfl
      · exact hi
      · exact middle_neg hi
    obtain ⟨t,ht,hm'⟩ := small_step (middle_near hm) y
    exact inactive hm' ((ho _ (hy t ht)).mono h)
  have hu : unit5 = ∑ i : Fin 5, e5 i := by
    funext i
    simp [unit5,e5,Pi.single_apply]
  rw [hu,map_sum] at hL
  simp [he] at hL

lemma no_half_axis (u v L : Form X) (hu : ∃ x : X, u x < 0 ∧ v x = 0)
    (h : ∀ x, u x < 0 ∧ v x = 0 → peak5 x - peak5 (-x) = L x) : False := by
  have cover : ∀ x ∈ LinearMap.ker v, peak5 x - peak5 (-x) = L x := by
    intro x hx
    have hv := LinearMap.mem_ker.mp hx
    rcases lt_trichotomy (u x) 0 with e|e|e
    · exact h x ⟨e,hv⟩
    · obtain ⟨y,huy,hvy⟩ := hu
      have a := ((Jet.peak5 x).sub (Jet.peak5 (-x)).comp_neg).tendsto y
      have b := (Jet.lin (z := x) L).tendsto y
      apply tendsto_nhds_unique a
      apply b.congr'
      filter_upwards [eventually_mem_nhdsWithin] with t ht
      refine (h (x + t • y) ⟨?_,by simp [hv,hvy]⟩).symm
      rw [map_add,map_smul,e,zero_add,smul_eq_mul]
      exact mul_neg_of_pos_of_neg ht huy
    have k := h (-x) ⟨by rw [map_neg]; exact neg_lt_zero.mpr e,by simp [hv]⟩
    rw [neg_neg,map_neg] at k
    linarith only [k]
  have hi := oddPeak5_finrank_le (LinearMap.ker v) L cover
  have lo := v.finrank_range_add_finrank_ker
  have hl := v.range.finrank_le
  simp only [finrank_pi,Fintype.card_fin,finrank_self] at lo hl
  omega

end ParSign
end MaxFive
end
end

/- ParSign -/
section
noncomputable section
open Filter
open scoped Topology
namespace MaxFive.Twin

open ParSign
variable (m : Twin)

lemma b_values (p q : ℝ) : ∃ x : X, m.u.b x = p ∧ m.v.b x = q := by
  obtain ⟨x,hu,hv⟩ := m.oddData.exists_values (m.u.s*p) (m.v.s*q)
  change m.u.s * m.u.b x = m.u.s * p at hu
  change m.v.s * m.v.b x = m.v.s * q at hv
  refine ⟨x,?_,?_⟩
  · rcases m.u.sign with h|h <;> simpa [h] using hu
  · rcases m.v.sign with h|h <;> simpa [h] using hv

lemma V_iff_b (x : X) : x ∈ m.oddData.V ↔ m.u.b x = 0 ∧ m.v.b x = 0 := by
  rw [m.oddData.mem_V]
  change (m.u.signedB x = 0 ∧ m.v.signedB x = 0) ↔ _
  constructor
  · exact fun h => ⟨m.u.b_eq_zero_of_signedB x h.1,m.v.b_eq_zero_of_signedB x h.2⟩
  · rintro ⟨hu,hv⟩
    rw [m.u.signedB_apply,m.v.signedB_apply,hu,hv,mul_zero,mul_zero]
    exact ⟨rfl,rfl⟩

def negCone (x : X) := m.u.b x < 0 ∧ m.v.b x < 0 ∧ 0 < m.v.w x

lemma negCone_joined : Joined m.negCone := by
  intro x y hx hy t ht
  exact ⟨segment_neg _ hx.1 hy.1 ht,segment_neg _ hx.2.1 hy.2.1 ht,
    segment_pos _ hx.2.2 hy.2.2 ht⟩

lemma negCone_near (x : X) (hx : m.negCone x) : ∀ᶠ z in 𝓝 x, m.negCone z :=
  (m.u.b.continuous_of_finiteDimensional.continuousAt.eventually_lt_const hx.1).and
    ((m.v.b.continuous_of_finiteDimensional.continuousAt.eventually_lt_const hx.2.1).and
      (m.v.w.continuous_of_finiteDimensional.continuousAt.eventually_const_lt hx.2.2))

lemma negCone_dir {y : X} (hy : m.negCone y) (x : X) (hx : x ∈ m.oddData.V) :
    ∃ z y : X, (z = x ∨ z = -x) ∧ ∀ t : ℝ, 0 < t → m.negCone (z + t • y) := by
  have a : ∃ z : X, (z = x ∨ z = -x) ∧ z ∈ m.oddData.V ∧ 0 ≤ m.v.w z := by
    rcases le_total 0 (m.v.w x) with h|h
    · exact ⟨x,.inl rfl,hx,h⟩
    · exact ⟨-x,.inr rfl,m.oddData.V.neg_mem hx,by rw [map_neg]; exact neg_nonneg.mpr h⟩
  obtain ⟨z,e,hz,h⟩ := a
  obtain ⟨hu,hv⟩ := (m.V_iff_b z).mp hz
  refine ⟨z,y,e,fun t ht => ?_⟩
  rw [negCone,map_add,map_add,map_add,map_smul,map_smul,map_smul,smul_eq_mul,
    smul_eq_mul,smul_eq_mul,hu,hv,zero_add,zero_add]
  refine ⟨mul_neg_of_pos_of_neg ht hy.1,mul_neg_of_pos_of_neg ht hy.2.1,?_⟩
  exact add_pos_of_nonneg_of_pos h (mul_pos ht hy.2.2)

lemma negCone_point {z : X} (hz : z ∈ m.oddData.V) (hne : m.v.w z ≠ 0) :
    ∃ y, m.negCone y := by
  obtain ⟨x,hx,kx⟩ := m.b_values (-1) (-1)
  obtain ⟨hu,hv⟩ := (m.V_iff_b z).mp hz
  refine ⟨x + ((1-m.v.w x)/m.v.w z) • z,?_,?_,?_⟩
  · simp [hx,hu]
  · simp [kx,hv]
  rw [map_add,map_smul,smul_eq_mul,div_mul_cancel₀ _ hne]
  linarith

namespace Parallel
variable {m} {a t : ℝ} (h : m.Parallel a t)
include h

theorem V_le (ha : 0 < a) : m.oddData.V ≤ LinearMap.ker m.v.w := by
  intro z hz
  rw [LinearMap.mem_ker]
  by_contra hne
  obtain ⟨y,hy⟩ := m.negCone_point hz hne
  have hu : m.u.FixedOrOpposite m.negCone :=
    .inr fun x hx => ⟨by rw [h.uw]; exact mul_pos ha hx.2.2,hx.1⟩
  have hv : m.v.FixedOrOpposite m.negCone := .inr fun _ hx => ⟨hx.2.2,hx.2.1⟩
  obtain ⟨L,hL,he⟩ := m.saturation_form m.negCone_joined hu hv
  exact no_open_cone m.oddData L hL he m.negCone_near (m.negCone_dir hy)

theorem first_nonneg (ha : 0 < a) {c : ℝ}
    (hc : ∀ x, m.v.b x = 0 → m.v.w x = c*m.u.b x) : 0 ≤ c := by
  by_contra! hn
  let P := fun x => m.u.b x < 0 ∧ m.v.b x = 0
  have hj : Joined P := fun _ _ hx hy _ ht =>
    ⟨segment_neg _ hx.1 hy.1 ht,segment_zero _ hx.2 hy.2⟩
  have hu : m.u.FixedOrOpposite P := by
    right
    intro x hx
    rw [h.uw,hc x hx.2]
    exact ⟨mul_pos ha (mul_pos_of_neg_of_neg hn hx.1),hx.1⟩
  have hv : m.v.FixedOrOpposite P := .inl fun _ hx => hx.2
  obtain ⟨L,_,he⟩ := m.saturation_form hj hu hv
  obtain ⟨x,hx,kx⟩ := m.b_values (-1) 0
  exact no_half_axis _ _ L ⟨x,by rw [hx]; norm_num,kx⟩ he

omit h in
theorem second_nonneg {d : ℝ}
    (hd : ∀ x, m.u.b x = 0 → m.v.w x = d*m.v.b x) : 0 ≤ d := by
  by_contra! hn
  let P := fun x => m.v.b x < 0 ∧ m.u.b x = 0
  have hj : Joined P := fun _ _ hx hy _ ht =>
    ⟨segment_neg _ hx.1 hy.1 ht,segment_zero _ hx.2 hy.2⟩
  have hu : m.u.FixedOrOpposite P := .inl fun _ hx => hx.2
  have hv : m.v.FixedOrOpposite P := by
    right
    intro x hx
    rw [hd x hx.2]
    exact ⟨mul_pos_of_neg_of_neg hn hx.1,hx.1⟩
  obtain ⟨L,_,he⟩ := m.saturation_form hj hu hv
  obtain ⟨x,hx,kx⟩ := m.b_values 0 (-1)
  exact no_half_axis _ _ L ⟨x,by rw [kx]; norm_num,hx⟩ he

theorem decompose_w (ha : 0 < a) :
    ∃ c d : ℝ, 0 ≤ c ∧ 0 ≤ d ∧ m.v.w = c • m.u.b + d • m.v.b := by
  obtain ⟨x,hx,kx⟩ := m.b_values 1 0
  obtain ⟨y,hy,ky⟩ := m.b_values 0 1
  have he (z : X) : m.v.w z = m.v.w x * m.u.b z + m.v.w y * m.v.b z := by
    have hz : z - m.u.b z • x - m.v.b z • y ∈ m.oddData.V := by
      rw [m.V_iff_b]
      simp [hx,kx,hy,ky]
    have e := LinearMap.mem_ker.mp (h.V_le ha hz)
    simp only [map_sub,map_smul,smul_eq_mul] at e
    linarith only [e]
  refine ⟨m.v.w x,m.v.w y,h.first_nonneg ha ?_,second_nonneg (m := m) ?_,?_⟩
  · intro z hz
    rw [he z,hz,mul_zero,add_zero]
  · intro z hz
    rw [he z,hz,mul_zero,zero_add]
  apply LinearMap.ext
  intro z
  exact he z

theorem ratio_of_kill (hz : ∀ x, m.v.w x = 0 → m.v.b x = 0) :
    ∃ k : ℝ, 0 < k ∧ m.v.w = k • m.v.b := by
  obtain ⟨x,hx⟩ := exists_one h.ne
  have hb : m.v.b = m.v.b x • m.v.w := by
    apply LinearMap.ext
    intro y
    have e := hz (y - m.v.w y • x) (by simp [hx])
    rw [map_sub,map_smul,smul_eq_mul] at e
    rw [LinearMap.smul_apply,smul_eq_mul,mul_comm]
    exact sub_eq_zero.mp e
  have hn : m.v.b x ≠ 0 := by
    intro hn
    obtain ⟨y,_,hy⟩ := m.b_values 0 1
    rw [hb,hn,zero_smul,LinearMap.zero_apply] at hy
    exact zero_ne_one hy
  have e : m.v.w = (m.v.b x)⁻¹ • m.v.b := by
    exact ((congrArg (fun z : Form X => (m.v.b x)⁻¹ • z) hb).trans
      (inv_smul_smul₀ hn m.v.w)).symm
  have hk : 0 ≤ (m.v.b x)⁻¹ := second_nonneg (m := m) fun y _ => LinearMap.congr_fun e y
  exact ⟨_,lt_of_le_of_ne hk (inv_ne_zero hn).symm,e⟩

theorem strong_ratio (ht : a < t) : ∃ k : ℝ, 0 < k ∧ m.v.w = k • m.v.b :=
  h.ratio_of_kill (fun _ e => h.strong_b ht e)

theorem strong_ratio_b (ht : a < t) : ∃ k : ℝ, 0 < k ∧ m.v.b = k • m.v.w := by
  obtain ⟨k,hk,e⟩ := h.strong_ratio ht
  exact ⟨k⁻¹,inv_pos.mpr hk,by rw [e,inv_smul_smul₀ hk.ne']⟩

end Parallel

namespace Border
variable {m} {a : ℝ} (h : m.Border a)
include h

lemma b_zero_of_neg (he : ∃ x ∈ m.oddData.V, m.u.g x < 0)
    (y : X) (hy : m.v.w y = 0) : m.v.b y = 0 := by
  obtain ⟨x,hx,hg⟩ := he
  have hw : m.v.w x = 0 := h.V_le h.pos hx
  have hw' : m.u.w (-x) = 0 := by rw [map_neg,h.kill hw,neg_zero]
  have hb := ((m.V_iff_b x).mp hx).1
  rw [m.u.b_apply,m.u.minus_eq _ hw',sub_eq_zero] at hb
  have hg' : m.u.g (-x) < 0 := hb ▸ hg
  have hl : ∀ᶠ z in 𝓝 x, m.u.g z < 0 ∧ m.u.g (-z) < 0 :=
    (m.u.sh.cont.continuousAt.eventually_lt_const hg).and
      ((m.u.sh.cont.comp continuous_neg).continuousAt.eventually_lt_const hg')
  obtain ⟨r,hr,h₁,h₂⟩ := small_step hl y
  have hp : m.v.w (x + r • y) = 0 := by simp [hw,hy]
  have hn : m.v.w (-(x + r • y)) = 0 := by rw [map_neg,hp,neg_zero]
  have hz : m.v.b (x + r • y) = 0 := by
    rw [m.v.b_apply,m.v.minus_eq _ hn,h.strong_zero_of_weak_neg h.lt h.pos hp h₁,
      h.strong_zero_of_weak_neg h.lt h.pos hn h₂,sub_zero]
  rw [map_add,((m.V_iff_b x).mp hx).2,zero_add,map_smul,smul_eq_mul] at hz
  exact (mul_eq_zero.mp hz).resolve_left hr.ne'

theorem ratio_of_neg (he : ∃ x ∈ m.oddData.V, m.u.g x < 0) :
    ∃ k : ℝ, 0 < k ∧ m.v.w = k • m.v.b :=
  h.ratio_of_kill (h.b_zero_of_neg he)

theorem ratio_b_of_neg (he : ∃ x ∈ m.oddData.V, m.u.g x < 0) :
    ∃ k : ℝ, 0 < k ∧ m.v.b = k • m.v.w := by
  obtain ⟨k,hk,e⟩ := h.ratio_of_neg he
  exact ⟨k⁻¹,inv_pos.mpr hk,by rw [e,inv_smul_smul₀ hk.ne']⟩

end Border

end MaxFive.Twin
end
end

/- TwoAxes -/
section
noncomputable section
namespace MaxFive.Twin

variable {m : Twin} {a b : ℝ} {W : Submodule ℝ X}
  {F : m.Field W} {y z w : X} {P Q : Form X}

structure Separated (W : Submodule ℝ X) (P Q : Form X) : Prop where
  common : ∀ x ∈ W, P x = Q x
  diff : P ≠ Q

theorem Separated.rev (d : Separated W P Q) : Separated W Q P :=
  ⟨fun x hx => (d.common x hx).symm,d.diff.symm⟩

theorem Separated.axes (d : Separated W P Q) (u v : Form X)
    (mem : ∀ x : X, x ∈ W ↔ u x = 0 ∧ v x = 0)
    (free : ∀ s t : ℝ, ∃ x : X, u x = s ∧ v x = t)
    (l : ∀ x : X, u x = 1 → v x = 0 → P x = Q x)
    (r : ∀ x : X, v x = 1 → u x = 0 → P x = Q x) : False := by
  obtain ⟨a,i,j⟩ := free 1 0
  obtain ⟨b,f,g⟩ := free 0 1
  apply d.diff
  apply LinearMap.ext
  intro x
  have z : x - u x • a - v x • b ∈ W := by
    rw [mem]
    simp [i,j,f,g]
  have t := d.common _ z
  simpa only [map_sub,map_smul,l a i j,r b g f,sub_left_inj] using t

namespace Plane
variable (h : Plane m a b W)
include h

theorem no_cross (d : Separated W P Q)
    (k : F.Good z) (l : F.Good w) (p : PeakPair z P) (q : PeakPair w Q)
    (tz : 0 < m.T z) (ns : 0 < m.N (-z))
    (tw : 0 < m.T w) (nr : 0 < m.N (-w)) : False := by
  apply d.axes m.u.b m.v.b (by rw [h.kernel]; exact m.V_iff_b) m.b_values
  · intro x u v
    exact sub_left_inj.mp ((h.cross_constant k p tz ns x u v).trans
      (h.cross_constant l q tw nr x u v).symm)
  intro x u v
  exact sub_left_inj.mp ((h.swap.cross_constant k.swap p tz ns x u v).trans
    (h.swap.cross_constant l.swap q tw nr x u v).symm)

theorem axes (F : m.Field W) (d : Separated W P Q)
    (l : ∀ x : X, Test F a b x → P x = Q x)
    (r : ∀ x : X, Test F.swap b a x → P x = Q x) : False :=
  d.axes m.u.w m.v.w (by rw [h.kernel]; exact h.ker_iff) h.free
    (fun x u v => l x ⟨h,u,v⟩) (fun x u v => r x ⟨h.swap,u,v⟩)

end Plane

end MaxFive.Twin
end
end

/- TwoDry -/
section
noncomputable section
namespace MaxFive.Twin

variable {m : Twin} {a b : ℝ} {W : Submodule ℝ X}
  {F : m.Field W} {y z w : X} {P Q : Form X}

namespace Test

variable (h : Test F a b y)
include h

lemma clear_zero (k : F.Good z) (e : B F y = 0) : Clear F z y := by
  obtain ⟨_,p,q⟩ := h.force_zero k e
  exact ⟨(h.zero_total k p).2,(h.zero_total k q).2⟩

lemma compare_zero (k : F.Good z) (l : F.Good w) (p : PeakPair z P) (q : PeakPair w Q)
    (e : B F y = 0) : P y = Q y := by
  exact h.compare_eq k l p q (h.clear_zero k e) (h.clear_zero k.neg e)
    (h.clear_zero l e) (h.clear_zero l.neg e)
    ((h.force_zero k e).1.trans (h.force_zero l e).1.symm)

theorem compare_double (k : F.Good z) (l : F.Good w) (p : PeakPair z P) (q : PeakPair w Q)
    (tz : 0 < m.T z) (nz : 0 < m.N z) (ts : 0 < m.T (-z)) (ns : 0 < m.N (-z)) :
    P y = Q y := by
  have r := (h.dry k tz nz).1
  have s := (h.dry k.neg ts ns).1
  rw [F.u.Q_neg k.u] at s
  apply h.compare_zero k l p q
  linarith only [r,s]

lemma clear_dry (k : F.Good z) (l : F.Good w)
    (tz : 0 < m.T z) (nz : 0 < m.N z) (ts : m.T (-z) = 0)
    (tw : 0 < m.T w) (nw : 0 < m.N w) (nr : 0 < m.N (-w)) :
    Clear F (-z) y := by
  obtain ⟨r,s⟩ := h.paired_dry k tz nz
  rcases le_or_gt (B F y) 0 with e|e
  · have r' := r.trans_le (min_le_right _ _)
    have s' := s.trans_le (min_le_right _ _)
    refine ⟨(h.zero_total k.neg (le_antisymm ?_ (h.total_nonneg k.neg y))).2,
      (h.zero_total k.neg (le_antisymm ?_ (h.total_nonneg k.neg (-y)))).2⟩ <;>
      linarith only [r',s',e]
  obtain ⟨u,v⟩ := h.paired_dry l tw nw
  simp only [Field.total,F.n.loss_zero nr,add_zero] at u v r s
  have i := h.q_nonneg k.neg y
  have j := h.q_nonneg k.neg (-y)
  have d := F.t.loss_pair_eq (h.data l.neg).2.2.2.2.1
    (show 0 < F.t.loss (-w) y from (lt_min (sub_pos.mpr h.left_lt) (by positivity)).trans_eq u.symm)
    (show 0 < F.t.loss (-w) (-y) from (lt_min h.left (by positivity)).trans_eq v.symm)
  have m' := F.t.loss_pair_min ts y
  constructor <;> linarith only [i,j,d,m',u,v,r,s]

theorem compare_dry (k : F.Good z) (l : F.Good w) (p : PeakPair z P) (q : PeakPair w Q)
    (tz : 0 < m.T z) (nz : 0 < m.N z) (ts : m.T (-z) = 0)
    (tw : 0 < m.T w) (nw : 0 < m.N w) (nr : 0 < m.N (-w)) :
    P y = Q y :=
  h.compare_eq k l p q (clear_of_pos F nz y) (h.clear_dry k l tz nz ts tw nw nr)
    (clear_of_pos F nw y) (clear_of_pos F nr y)
    ((h.dry k tz nz).1.trans (h.dry l tw nw).1.symm)

end Test

end MaxFive.Twin
end
end

/- TwoSaturated -/
section
noncomputable section
namespace MaxFive.Twin

variable {m : Twin} {a b : ℝ} {W : Submodule ℝ X}
  {F : m.Field W} {y z w : X} {P Q : Form X}

namespace Test

def Full (F : m.Field W) (a : ℝ) (z y : X) :=
  F.total z y = 1-a ∧ F.total z (-y) = a

variable (h : Test F a b y)
include h

lemma sat_sign (k : F.Good z) (f : Full F a z y) :
    0 ≤ F.u.d z y - m.u.delta y ∧ F.u.d z (-y) - m.u.delta (-y) ≤ 0 := by
  have p := (h.pos k).symm.trans f.1
  have q := (h.neg k).symm.trans f.2
  have r := p.symm.trans_le (min_le_right _ _)
  have s := q.symm.trans_le (min_le_right _ _)
  dsimp only [B,C] at r s
  rw [F.u.d_neg,map_neg,Profile.d]
  have d := h.one
  rw [m.u.w_apply] at d
  rcases m.u.sign with t|t <;> rw [t] at d <;> constructor <;> linarith only [d,r,s]

lemma sat_gates (k : F.Good z) (f : Full F a z y) (g : Full F a (-z) y) :
    gates m.u F.u z y = 2 * (F.u.K y + F.u.P y) - 2 * m.u.delta y ∧
      gates m.u F.u z (-y) = 0 := by
  obtain ⟨u,v⟩ := h.sat_sign k f
  obtain ⟨i,j⟩ := h.sat_sign k.neg g
  constructor
  · rw [gates,rel_of_nonneg u,rel_of_nonneg i]
    linarith only [F.u.d_pair k.u y]
  rw [gates,rel_of_nonpos v,rel_of_nonpos j,add_zero]

theorem compare_full (k : F.Good z) (l : F.Good w) (p : PeakPair z P) (q : PeakPair w Q)
    (nz : Clear F z y) (ns : Clear F (-z) y) (nw : Clear F w y) (nr : Clear F (-w) y)
    (fz : Full F a z y) (fs : Full F a (-z) y) (fw : Full F a w y) (fr : Full F a (-w) y) :
    P y = Q y := by
  have u := h.sat_gates k fz fs
  have v := h.sat_gates l fw fr
  exact h.compare k l p q nz ns nw nr (u.1.trans v.1.symm) (u.2.trans v.2.symm)

end Test

end MaxFive.Twin
end
end

/- TwoQuiet -/
section
noncomputable section
namespace MaxFive.Twin

variable {m : Twin} {a b : ℝ} {W : Submodule ℝ X}
  {F : m.Field W} {y z w : X} {P Q : Form X}

namespace Plane
variable (h : Plane m a b W)
include h

lemma loss_const {x : X} (k : F.Good z) (l : F.Good w)
    (nz : 0 < m.N z) (nw : 0 < m.N w) (nr : 0 < m.N (-w))
    (u : F.total z x = F.total w x) (v : F.total z x = F.total (-w) x)
    (d : 0 < F.total z x) : F.t.Q z x = 0 := by
  have s := d.trans_eq u
  have r := d.trans_eq v
  simp only [Field.total,F.n.loss_zero nz,F.n.loss_zero nw,F.n.loss_zero nr,add_zero] at u v d s r
  have a := (F.t.loss_pos (h.data k).2.2.2.2.1 d).2
  have b := (F.t.loss_pos (h.data l).2.2.2.2.1 s).2
  have c := (F.t.loss_pos (h.data l.neg).2.2.2.2.1 r).2
  rw [Profile.d] at a b c
  rw [F.t.Q_neg l.t] at c
  linarith only [a,b,c,u,v]

end Plane

namespace Test
variable (h : Test F a b y)
include h

lemma quiet_full (k : F.Good z)
    (f : Full F a z y) (nz : 0 < m.N z)
    (e : F.t.loss (-z) y = F.t.loss z y)
    (d : F.t.loss (-z) (-y) = F.t.loss z (-y)) :
    Clear F (-z) y ∧ Full F a (-z) y := by
  obtain ⟨p,q⟩ := h.bounds k.neg
  obtain ⟨r,s⟩ := f
  simp only [Field.total,F.n.loss_zero nz,add_zero] at r s p q
  have u := h.q_nonneg k.neg y
  have v := h.q_nonneg k.neg (-y)
  have w : F.n.loss (-z) y = 0 := by linarith only [e,r,p,u]
  have j : F.n.loss (-z) (-y) = 0 := by linarith only [d,s,q,v]
  exact ⟨⟨w,j⟩,by rw [Field.total,w,add_zero,e,r],by rw [Field.total,j,add_zero,d,s]⟩

theorem compare_quiet (k : F.Good z) (l : F.Good w) (p : PeakPair z P) (q : PeakPair w Q)
    (tz : m.T z = 0) (ts : m.T (-z) = 0) (tw : m.T w = 0) (tr : m.T (-w) = 0)
    (nz : 0 < m.N z) (nw : 0 < m.N w) (nr : 0 < m.N (-w)) :
    P y = Q y := by
  have u := h.equal_losses k l tz tw nz nw
  have v := h.equal_losses k l.neg tz tr nz nr
  by_cases r : F.total z y = 0 ∧ F.total z (-y) = 0
  · have d := (h.pin l (u.1.symm.trans r.1) (u.2.symm.trans r.2)).1
    have e := (h.pin l.neg (v.1.symm.trans r.1) (v.2.symm.trans r.2)).1
    rw [F.u.Q_neg l.u] at e
    exact h.compare_zero k l p q (by linarith only [d,e])
  have c : F.t.Q z y = 0 := by
    rcases (h.total_nonneg k y).eq_or_lt with i|i
    · have j := lt_of_le_of_ne (h.total_nonneg k (-y)) (fun t => r ⟨i.symm,t.symm⟩)
      have t := h.loss_const k l nz nw nr u.2 v.2 j
      rwa [map_neg,neg_eq_zero] at t
    exact h.loss_const k l nz nw nr u.1 v.1 i
  have i : F.t.loss (-z) y = F.t.loss z y := by
    rw [F.t.loss_at ts,F.t.loss_at tz,Profile.d,Profile.d,F.t.Q_neg k.t,c,neg_zero]
  have j : F.t.loss (-z) (-y) = F.t.loss z (-y) := by
    rw [F.t.loss_at ts,F.t.loss_at tz,F.t.d_neg,F.t.d_neg,F.t.Q_neg k.t,c,neg_zero]
  by_cases f : Full F a z y
  · obtain ⟨o,g⟩ := h.quiet_full k f nz i j
    exact h.compare_full k l p q (clear_of_pos F nz y) o (clear_of_pos F nw y)
      (clear_of_pos F nr y) f g ⟨u.1.symm.trans f.1,u.2.symm.trans f.2⟩
      ⟨v.1.symm.trans f.1,v.2.symm.trans f.2⟩
  have d := (h.flat k l u).resolve_right f
  have e := (h.flat k l.neg v).resolve_right f
  rw [F.u.Q_neg l.u] at e
  obtain ⟨o,g⟩ := h.congr k.neg k (by rw [F.u.Q_neg k.u]; linarith only [d,e])
  simp only [Field.total,F.n.loss_zero nz,add_zero,i,j] at o g
  exact h.compare_eq k l p q (clear_of_pos F nz y)
    ⟨by linarith only [o],by linarith only [g]⟩ (clear_of_pos F nw y) (clear_of_pos F nr y) d

end Test

end MaxFive.Twin
end
end

