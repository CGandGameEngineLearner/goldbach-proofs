import Mathlib
import Conjectures.Mathoverflow.LetacOneLighter.Comparison
import Conjectures.Mathoverflow.LetacOneLighter.Trinomials

/-! Unit matrices after translation. At any total, two entries already summing
to one clear the rest of their row. Reflection also clears their columns. -/

noncomputable section

namespace Lighter

open Finset

namespace Game

variable (G : Game)

structure Next (u v : ℤ) : Prop where
  left : u ∈ G.U
  right : v ∈ G.U
  lt : u < v
  gap : ∀ w ∈ G.U, u < w → w < v → False

theorem next_to {u v : ℤ} (hu : u ∈ G.U) (hv : v ∈ G.U) (hl : u < v) :
    ∃ w, G.Next u w ∧ w ≤ v := by
  let V := G.U.filter (u < ·)
  have ne : V.Nonempty := ⟨v,mem_filter.mpr ⟨hv,hl⟩⟩
  obtain ⟨h1,h2⟩ := mem_filter.mp (min'_mem V ne)
  refine ⟨_,⟨hu,h1,h2,?_⟩,min'_le _ _ (mem_filter.mpr ⟨hv,hl⟩)⟩
  exact fun w hw hl ht => ht.not_ge (min'_le V w (mem_filter.mpr ⟨hw,hl⟩))

theorem filled {i u v : ℤ} (hu : u ∈ G.U) (hv : v ∈ G.U) (hne : u ≠ v)
    (h : G.b (i-u) + G.b (i-v) = 1)
    {w : ℤ} (hw : w ∈ G.U) (hwu : w ≠ u) (hwv : w ≠ v) : G.b (i-w) = 0 := by
  have b := (G.part i).trans (G.bit i).le
  have hw' := mem_erase.mpr ⟨hwu,hw⟩
  have t := single_le_sum (f := fun x => G.b (i-x))
    (fun _ _ => G.nn _) (mem_erase.mpr ⟨hwv,hw'⟩)
  rw [roll,← add_sum_erase _ _ hu,← add_sum_erase _ _ (mem_erase.mpr ⟨hne.symm,hv⟩)] at b
  exact le_antisymm (by linarith only [b,h,t]) (G.nn _)

theorem two_terms {i u v : ℤ} (hu : u ∈ G.U) (hv : v ∈ G.U) (hne : u ≠ v)
    (h : ∀ w ∈ G.U, w ≠ u → w ≠ v → G.b (i-w) = 0) :
    roll G.U G.b i = G.b (i-u) + G.b (i-v) := by
  rw [roll,← add_sum_erase _ _ hu,sum_eq_single_of_mem v (mem_erase.mpr ⟨hne.symm,hv⟩)]
  intro w hw hv'
  obtain ⟨ne,hw⟩ := mem_erase.mp hw
  exact h w hw ne hv'

/-- Conditions at a translate of the unit matrix. -/
structure Clean (z : ℤ) : Prop where
  one : G.b z = 1
  diag : G.b (z+G.t) = 1-G.a
  upper : ∀ {u v : ℤ}, u ∈ G.U → v ∈ G.U → u < v → G.b (z+G.t+u-v) = 0

theorem base_clean : G.Clean 0 := by
  refine ⟨G.start,by simpa using G.first,?_⟩
  intro u v hu hv h
  rw [zero_add]
  have e := (G.pair (G.t+u) hu hv h.ne).trans ((G.part _).trans (G.bit _).le)
  rw [add_sub_cancel_right,G.first] at e
  exact (G.early _ (by omega : G.t+u-v < G.t)).empty (by linarith [G.a1])

theorem clean_column (hs : Mirror G.U G.m = G.U) {z : ℤ} (c : G.Clean z)
    {v w u : ℤ} (hv : v ∈ G.U) (hw : w ∈ G.U) (hu : u ∈ G.U) (vw : v < w) (wu : w < u)
    (h : G.b (z+G.t+w-v) = G.a) : G.b (z+G.t+u-v) = 0 := by
  let i := z+G.t+(G.m-v)
  have a : G.b (i-(G.m-v)) + G.b (i-(G.m-w)) = 1 := by
    rw [show i-(G.m-v)=z+G.t by dsimp [i];omega,
      show i-(G.m-w)=z+G.t+w-v by dsimp [i];omega,c.diag,h]
    ring
  rw [show z+G.t+u-v=i-(G.m-u) by dsimp [i];omega]
  exact G.filled (G.opposite hs hv) (G.opposite hs hw) (by omega) a
    (G.opposite hs hu) (by omega) (by omega)

theorem clean_edge (hs : Mirror G.U G.m = G.U) {z : ℤ} (c : G.Clean z)
    {v u : ℤ} (e : G.Next v u) : G.b (z+G.t+u-v) = G.a := by
  suffices ∀ n : ℕ, ∀ p q : ℤ, q < n → G.Next p q → G.b (z+G.t+q-p) = G.a from
    this (u+1).toNat _ _ (by omega) e
  intro n
  induction n with
  | zero =>
    intro p q h eq
    have := G.u0 eq.right
    omega
  | succ n ih =>
    intro p q hn eq
    have hh := eq.lt
    have x := G.on_block (show 0 < G.b (z+G.t) by rw [c.diag]; linarith [G.a1]) eq.right
    have y := G.sat c.one eq.right G.lo (by have := G.u0 eq.left; omega)
    rw [sub_zero] at y
    rw [C,show z+G.t+q-G.t=z+q by omega,y,mul_zero,add_zero,
      G.two_terms eq.right eq.left hh.ne.symm,add_sub_cancel_right,c.diag] at x
    · linarith
    · intro j hj hq hp
      rcases lt_or_gt_of_ne hq with h|h
      · have a : j < p := by
          by_contra! bad
          exact eq.gap j hj (bad.lt_of_ne hp.symm) h
        obtain ⟨w,ew,lw⟩ := G.next_to hj eq.left a
        exact G.clean_column hs c hj ew.right eq.right ew.lt (by omega)
          (ih _ _ (by omega) ew)
      · exact c.upper eq.right hj h

theorem clean_skip (hs : Mirror G.U G.m = G.U) {z : ℤ} (c : G.Clean z)
    {v w u : ℤ} (hv : v ∈ G.U) (hw : w ∈ G.U) (hu : u ∈ G.U) (vw : v < w) (wu : w < u) :
    G.b (z+G.t+u-v) = 0 := by
  obtain ⟨p,ep,hp⟩ := G.next_to hv hw vw
  exact G.clean_column hs c hv ep.right hu ep.lt (by omega) (G.clean_edge hs c ep)

end Game

end Lighter

/-! Consequences of the matrix at zero. Consecutive distances are all at least r. -/

noncomputable section

namespace Lighter

open Finset

namespace Game

variable (G : Game)

theorem first_edge : G.Next 0 G.r :=
  ⟨G.lo,G.ru,G.r0,fun _ hu hp hl => hl.not_ge (G.rmin hu hp.ne')⟩

theorem next_weight (hs : Mirror G.U G.m = G.U) {u v : ℤ} (e : G.Next u v) :
    G.b (G.t+v-u) = G.a := by simpa using G.clean_edge hs G.base_clean e

theorem skip_weight (hs : Mirror G.U G.m = G.U) {u v w : ℤ} (hu : u ∈ G.U)
    (hv : v ∈ G.U) (hw : w ∈ G.U) (p : u < v) (q : v < w) :
    G.b (G.t+w-u) = 0 := by simpa using G.clean_skip hs G.base_clean hu hv hw p q

theorem gap_weight (hs : Mirror G.U G.m = G.U) : G.b (G.t+G.r) = G.a := by
  simpa using G.next_weight hs G.first_edge

theorem upper_gap (hs : Mirror G.U G.m = G.U) {u : ℤ} (hu : u ∈ G.U)
    (h : G.r < u) : G.b (G.t+u) = 0 := by
  simpa using G.skip_weight hs G.lo G.ru hu G.r0 h

theorem weight_t {u : ℤ} (hs : Mirror G.U G.m = G.U) (hu : u ∈ G.U) (h : u ≠ 0) :
    G.b (G.t+u) = 0 ∨ G.b (G.t+u) = G.a := by
  rcases (G.rmin hu h).eq_or_lt with e|e
  · exact .inr (by rw [← e,G.gap_weight hs])
  · exact .inl (G.upper_gap hs hu e)

theorem min_edge (hs : Mirror G.U G.m = G.U) {u v : ℤ} (e : G.Next u v) :
    u+G.r ≤ v := by
  by_contra! bad
  have y := G.next_weight hs e
  have z := G.off e.right e.left e.lt.ne'
  have h := G.self (show 0 < G.b (G.t+v-u) by rw [y]; exact G.a0)
  rw [C,show G.t+v-u-G.t=v-u by omega,z,mul_zero,add_zero] at h
  rw [roll_head G.lo] at h
  · exact G.a1.ne (y.symm.trans h)
  · intro w hw hn
    have k := G.rmin hw hn
    have b := (G.pair (G.t+v-u) G.lo hw hn.symm).trans h.le
    rw [sub_zero,y] at b
    exact (G.early _ (by omega)).empty (by linarith [G.a0])

theorem steps (hs : Mirror G.U G.m = G.U) {u v : ℤ} (hu : u ∈ G.U)
    (hv : v ∈ G.U) (h : u < v) : u+G.r ≤ v := by
  obtain ⟨_,p,q⟩ := G.next_to hu hv h
  exact (G.min_edge hs p).trans q

theorem step_next (hs : Mirror G.U G.m = G.U) {u : ℤ} (hu : u ∈ G.U) (hv : u+G.r ∈ G.U) :
    G.Next u (u+G.r) :=
  ⟨hu,hv,by have := G.r0;omega,fun _ hw p q => q.not_ge (G.steps hs hu hw p)⟩

theorem step_skip (hs : Mirror G.U G.m = G.U) {u : ℤ} (hu : u ∈ G.U)
    (hv : u+G.r ∈ G.U) {v : ℤ} (h : v ∈ G.U) (l : u+G.r < v) :
    G.b (G.t+v-u) = 0 :=
  G.skip_weight hs hu hv h (by have := G.r0;omega) l

end Game

end Lighter

/-! Two initial coordinates, and evaluation of the distinguished coordinate on the first two weights. -/

noncomputable section

namespace Lighter

open Finset

namespace Law

variable {a : ℝ} (L : Law a)

theorem sig_bit (h : L.e 1 = 1) {x : ℝ} (hx : Bit x) : L.sig x = x := by
  rcases hx with rfl|rfl
  · exact map_zero _
  · exact L.sig_one.trans h

theorem sig_sum (x : ℝ) (n : ℕ) (hn : n ≤ L.d)
    (hz : ∀ j, n ≤ j → j < L.d → L.cut j x = 0) :
    L.sig x = ∑ j ∈ range n, L.e (j+1)*L.cut j x := by
  rw [L.sig_formula]
  symm
  refine sum_subset (range_mono hn) ?_
  intro j h g
  rw [hz j (not_lt.mp (fun p => g (mem_range.mpr p))) (mem_range.mp h),mul_zero]

theorem ca : L.cut 0 a = L.e 1 := by
  simpa using (L.cut_weight 1).trans L.sig_one

theorem ca_step {j : ℕ} (hj : j+1 < L.d) : L.cut (j+1) a = -L.cut j 1 := by
  simpa using L.cut_step 1 hj

theorem sig_first (e : L.e 1 = 1) : L.sig (1-a) = L.e 2 := by
  have h (j) (hj : j < L.d) : L.cut j (1-a) = if j=1 then 1 else 0 := by
    rw [map_sub,L.cut_one j hj]
    cases j with
    | zero => simp [L.ca,e]
    | succ j =>
      rw [L.ca_step hj,L.cut_one j (by omega)]
      simp
  rw [L.sig_formula,sum_eq_single_of_mem 1 (mem_range.mpr L.big),
    h 1 L.big]
  · norm_num
  · intro j hj hn
    simp [h j (mem_range.mp hj),hn]

theorem sig_second (e : L.e 1 = 1) (f : L.e 2 = 1) (d : 2 < L.d) :
    L.sig (1-a*(1-a)) = L.e 3 := by
  have h (j) (hj : j < L.d) : L.cut j (1-a*(1-a)) = if j=2 then 1 else 0 := by
    rw [map_sub,L.cut_one j hj]
    cases j with
    | zero => simp [L.cut_weight,L.sig_first e,f]
    | succ j =>
      rw [L.cut_step _ hj,map_sub,L.cut_one j (by omega)]
      cases j with
      | zero => simp [L.ca,e]
      | succ j =>
        rw [L.ca_step (by omega),L.cut_one j (by omega)]
        simp
  rw [L.sig_formula,sum_eq_single_of_mem 2 (mem_range.mpr d), h 2 d]
  · norm_num
  · intro j hj hn
    simp [h j (mem_range.mp hj),hn]

end Law

namespace Game

variable (G : Game) (L : Law G.a)

theorem low_sig {i : ℤ} (hi : i < 2*G.t) (e : L.e 1 = 1) (f : L.e 2 = 1) :
    L.sig (G.b i) = G.P L 0 i + G.P L 1 i := by
  rw [L.sig_sum _ 2 L.big]
  · norm_num [sum_range_succ,e,f,P]
  · intro j hj hd
    exact G.P_early L hd i (hi.trans_le
      (mul_le_mul_of_nonneg_right (by exact_mod_cast hj) G.t0.le))

theorem roll_unique {f g : Row} {l : ℤ} (hf : ∀ i < 0, f i = 0) (hg : ∀ i < 0, g i = 0)
    (he : ∀ i < l, roll G.U f i = roll G.U g i) (i : ℤ) (hi : i < l) : f i = g i := by
  suffices ∀ n : ℕ, ∀ j : ℤ, j < n → j < l → f j = g j from this (i+1).toNat _ (by omega) hi
  intro n
  induction n with
  | zero =>
    intro j hj _
    rw [hf _ (by omega),hg _ (by omega)]
  | succ n ih =>
    intro j hn hl
    apply sub_eq_zero.mp
    rw [← roll_difference (f := f) (g := g) G.lo, he j hl, sub_self]
    intro u hu hne
    have := G.u0 hu
    exact ih _ (by omega) (by omega)

theorem low_b (e : L.e 1 = 1) {i : ℤ} (hi : i < 2*G.t) :
    G.b i = G.P L 0 i + (1-G.a)*G.P L 1 i := by
  refine G.roll_unique (g := fun x => G.P L 0 x + (1-G.a)*G.P L 1 x)
    G.zero ?_ ?_ i hi
  · intro j hj
    simp [P,G.zero j hj]
  · intro j hj
    have h : roll G.U (fun x => G.P L 0 x + (1-G.a)*G.P L 1 x) j =
        roll G.U (G.P L 0) j + (1-G.a)*roll G.U (G.P L 1) j := by
      simp only [roll, sum_add_distrib, Finset.mul_sum]
    have p := G.early (j-G.t) (by omega)
    rw [h,G.P_head, G.P_succ L (j := 0) L.big,L.sig_bit e p,G.P_bit L p,C]
    ring

theorem low_P {i : ℤ} (hi : i < G.t) : G.P L 0 i = G.b i := G.P_bit L (G.early _ hi)

theorem low_X {i : ℤ} (hi : i < G.t) : G.X L 1 i = G.b i := by rw [G.X_one,G.low_P L hi]

theorem degree_obstruction (e1 : L.e 1 = 1) (d : 2 < L.d) {i : ℤ} (hi : i < 2*G.t) :
    G.a * G.b i ≠ 1-G.a := by
  intro e
  have h := congrArg (L.cut 2) e
  have c1 : L.cut 1 1 = 0 := by simp [L.cut_one 1 L.big]
  have c2 : L.cut 2 1 = 0 := by simp [L.cut_one 2 d]
  rw [L.cut_step _ d,map_sub,c2,L.ca_step d,c1] at h
  have t := congrArg (L.cut 1) e
  rw [L.cut_step _ L.big,map_sub,c1,L.ca_step L.big,L.initial] at t
  have u : G.P L 1 i = 0 := by unfold P; linarith
  have v : G.P L 0 i = -1 := by unfold P; linarith
  have w := G.low_b L e1 hi
  rw [u,v] at w
  linarith [G.nn i]

end Game

end Lighter

/-! Translate at t. We use the coordinate comparison of twinheterodox,
Sections 3–4, in the orientation t < s. -/

noncomputable section

namespace Lighter

open Finset

namespace Game

variable (G : Game) (L : Law G.a)

def δ := G.s-G.t

theorem delta_pos (ht : G.t < G.s) : 0 < G.δ := sub_pos.mpr ht

theorem reflect_roll (hs : Mirror G.U G.m = G.U) (f : Row) (z : ℤ) :
    roll G.U f (G.m+z) = ∑ u ∈ G.U, f (z+u) := by
  have h := mirror_sum G.U G.m (fun u => f (G.m+z-u))
  rw [hs] at h
  refine h.trans (sum_congr rfl fun u _ => ?_)
  congr 1
  omega

theorem e1 (ht : G.t < G.s) : L.e 1 = 1 := G.e_one L ht (G.many L ht)

theorem deg3 (ht : G.t < G.s) : 2 < L.d := by
  obtain ⟨k,hd⟩ := L.depart G.a0 G.a1 (G.first_bit L ht)
  exact hd.lo.trans_lt hd.hi

theorem K1 (ht : G.t < G.s) {i : ℤ} (hi : i < 2*G.s) :
    G.K L i = G.P L 0 (i-G.s) := by
  have h := G.K_short L (p := 1) (by have := L.big; omega) (i := i) (by norm_num;omega)
  simpa [sum_range_succ, G.e1 L ht,G.X_one] using h

theorem at_two (ht : G.t < G.s) : G.J L (2*G.t) =
    G.b (G.t-G.δ) + (1-L.e 2) := by
  have h := G.C_axis L L.big
  norm_num at h
  have p := G.delta_pos ht
  rw [G.J_tail, G.K1 L ht (by omega),G.X_head,h,show 2*G.t-G.t=G.t by omega,G.first,
    L.sig_first (G.e1 L ht), show 2*G.t-G.s=G.t-G.δ by unfold δ;omega,G.low_P L (by omega)]

theorem UK_t (ht : G.t < G.s) :
    roll G.U (G.K L) (G.m+G.t) = 1-L.e 2 + L.e 2*G.b (G.t-G.δ) := by
  have hm := G.sum_eq
  have h := G.UK_short L L.big (i := G.m+G.t) (by norm_num;omega)
  have p := G.delta_pos ht
  have hc := G.C_axis L L.big
  norm_num at hc
  norm_num [sum_range_succ,G.e1 L ht] at h
  rw [h, show G.m+G.t-G.s=2*G.t by omega,
    show G.m+G.t-2*G.s=G.t-G.δ by unfold δ;omega,
    G.X_head,hc,show 2*G.t-G.t=G.t by omega,G.first,L.sig_first (G.e1 L ht),
    G.low_X L (by omega)]

theorem tpos : 0 < G.b G.t := by rw [G.first]; linarith [G.a1]

theorem K_t_le (ht : G.t < G.s) {u : ℤ} (hu : u ∈ G.U) : G.K L (G.t+u) ≤ 0 := by
  by_cases h : u=0
  · rw [h,add_zero,G.K_floor L ht]
  rw [G.K_eq,G.on_block G.tpos hu,add_sub_cancel_left,G.vacant hu h,map_zero,add_zero]
  exact sub_nonpos.mpr (G.J_bit L (G.symmetry L ht) _).le

theorem second (ht : G.t < G.s) : L.e 2 = 1 ∧ G.b (G.t-G.δ) = 0 := by
  have hs := G.symmetry L ht
  have n := sum_nonpos (s := G.U) (f := fun u => G.K L (G.t+u)) (fun _ h => G.K_t_le L ht h)
  rw [← G.reflect_roll hs,G.UK_t L ht] at n
  have h := G.early (G.t-G.δ) (by have := G.delta_pos ht;omega)
  have z := h.empty (by
    by_contra! b
    rw [h.le.antisymm b] at n
    linarith)
  rw [z] at n
  have j := (G.J_bit L hs (2*G.t)).ge
  rw [G.at_two L ht,z] at j
  exact ⟨by linarith,z⟩

theorem e2 (ht : G.t < G.s) : L.e 2 = 1 := (G.second L ht).1

theorem deg4 (ht : G.t < G.s) : 3 < L.d := by
  obtain ⟨k,hd⟩ := L.depart G.a0 G.a1 (G.first_bit L ht)
  have p := hd.lo
  have q := hd.hi
  have h : k ≠ 2 := by
    intro e
    exact hd.ne (by rw [e,G.e1 L ht,G.e2 L ht])
  omega

theorem K_t (ht : G.t < G.s) {u : ℤ} (hu : u ∈ G.U) : G.K L (G.t+u) = 0 := by
  have h := G.UK_t L ht
  rw [G.reflect_roll (G.symmetry L ht),G.e2 L ht,(G.second L ht).2] at h
  have s : ∑ v ∈ G.U, G.K L (G.t+v) = 0 := by simpa using h
  rw [← add_sum_erase _ _ hu] at s
  have n : (∑ v ∈ G.U.erase u, G.K L (G.t+v)) ≤ 0 := sum_nonpos fun _ hv =>
    G.K_t_le L ht (mem_of_mem_erase hv)
  exact (G.K_t_le L ht hu).antisymm (by linarith)

theorem J_two (ht : G.t < G.s) : G.J L (2*G.t) = 0 := by
  rw [G.at_two L ht, (G.second L ht).2,G.e2 L ht]
  norm_num

theorem K_two (ht : G.t < G.s) : G.K L (2*G.t) = 0 := by
  rw [G.K1 L ht (by omega),show 2*G.t-G.s=G.t-G.δ by unfold δ;omega,
    G.P_zero L 0 (G.second L ht).2]

end Game

end Lighter

/-! Signs on the second translate. The descent by the difference of the
two lighter positions is Lemma 9 of twinheterodox. -/

noncomputable section

namespace Lighter

open Finset

namespace Game

variable (G : Game) (L : Law G.a)

def R (i : ℤ) := G.P L 0 i + G.P L 1 (i-G.δ)

theorem K_R (ht : G.t < G.s) {i : ℤ} (hi : i ≤ G.m) :
    G.K L (G.t+i) = G.R L (i-G.δ) := by
  have hm := G.sum_eq
  have e := G.K_short L L.big (i := G.t+i) (by norm_num;omega)
  norm_num [sum_range_succ,G.e1 L ht,G.e2 L ht] at e
  rw [e,G.X_one,G.X_P L (j := 1) L.big,R,
    show G.t+i-G.s=i-G.δ by unfold δ;omega,
    show G.t+i-2*G.s+(1:ℕ)*G.t=i-G.δ-G.δ by unfold δ;norm_num;omega]

theorem R_le (ht : G.t < G.s) {i : ℤ} (hi : i ≤ G.m) (hp : 0 < G.b i) :
    G.R L (i-G.δ) ≤ L.sig (G.b i) := by
  have h := G.extra hp
  rw [add_comm] at h
  rw [← G.K_R L ht hi,G.K_eq,h,add_sub_cancel_left]
  linarith [(G.J_bit L (G.symmetry L ht) (G.t+i)).le]

theorem R_on (ht : G.t < G.s) {u : ℤ} (hu : u ∈ G.U) :
    G.R L (2*G.t-u) = 0 := by
  have h := G.K_t L ht (G.opposite (G.symmetry L ht) hu)
  rw [G.K_R L ht (by have := G.u0 hu;omega),
    show G.m-u-G.δ=2*G.t-u by unfold δ;have := G.sum_eq;omega] at h
  exact h

theorem sig_whole (i : ℤ) : Whole (L.sig (G.b i)) := by
  rw [L.sig_formula]
  exact Whole.sum fun j hj => (L.int _).mul (G.P_whole L i j (mem_range.mp hj))

theorem low_sig_b (ht : G.t < G.s) {i : ℤ} (hi : i < 2*G.t) :
    L.sig (G.b i) = G.b i + G.a * G.P L 1 i := by
  rw [G.low_sig L hi (G.e1 L ht) (G.e2 L ht)]
  linarith only [G.low_b L (G.e1 L ht) hi]

theorem descent (ht : G.t < G.s) {i : ℤ} (hi : i < 2*G.t) (h : G.R L i ≤ 0) :
    0 ≤ G.P L 1 i := by
  suffices ∀ n : ℕ, ∀ j : ℤ, j < n → j < 2*G.t → G.R L j ≤ 0 → 0 ≤ G.P L 1 j from
    this (i+1).toNat _ (by omega) hi h
  intro n
  induction n with
  | zero =>
    intro j hj _ _
    rw [G.P_zero L 1 (G.zero j (by omega))]
  | succ n ih =>
    intro j hj hj' r
    by_contra! p
    have b := (G.nn j).lt_of_ne (fun e => p.ne (G.P_zero L 1 e.symm))
    have y : 0 < G.P L 0 j := by
      have q := mul_neg_of_pos_of_neg (sub_pos.mpr G.a1) p
      linarith only [q,b,G.low_b L (G.e1 L ht) hj']
    have w : L.sig (G.b j) ≤ 0 := (G.sig_whole L j).lt_one (by
      rw [G.low_sig_b L ht hj']
      exact (add_lt_of_neg_right (G.b j) (mul_neg_of_pos_of_neg G.a0 p)).trans_le (G.le_one j))
    have hd := G.delta_pos ht
    have m := G.sum_eq
    have a := ih (j-G.δ) (by omega) (by omega) ((G.R_le L ht (by omega) b).trans w)
    unfold R at r
    linarith

theorem off_sign (ht : G.t < G.s) {u : ℤ} (hu : u ∈ G.U) (hne : u ≠ 0) :
    0 ≤ L.sig (G.b (2*G.t-u)) ∧ 0 ≤ G.P L 1 (2*G.t-G.δ-u) := by
  have hi : 2*G.t-u < 2*G.t := by have := G.u0 hu; omega
  have r := G.R_on L ht hu
  have y := G.descent L ht hi r.le
  constructor
  · rw [G.low_sig_b L ht hi]
    exact add_nonneg (G.nn _) (mul_nonneg G.a0.le y)
  · have b : G.b (2*G.t-u) < 1 := by
      have w := G.bound (2*G.t) hu
      have v := (G.bit (2*G.t)).le
      rw [C,show 2*G.t-G.t=G.t by omega] at v
      linarith [mul_pos G.a0 G.tpos]
    have x := (G.P_whole L _ 0 (by have := L.big;omega)).lt_one
      (show G.P L 0 (2*G.t-u) < 1 from by
        linarith only [b,G.low_b L (G.e1 L ht) hi,mul_nonneg (sub_nonneg.mpr G.a1.le) y])
    rw [R,show 2*G.t-u-G.δ=2*G.t-G.δ-u by omega] at r
    linarith

theorem roll_dom {f : Row} (i : ℤ) (h : ∀ u ∈ G.U, u ≠ 0 → 0 ≤ f (i-u)) :
    f i ≤ roll G.U f i := by
  rw [roll,← add_sum_erase _ _ G.lo,sub_zero]
  exact le_add_of_nonneg_right (sum_nonneg fun u hu =>
    h u (mem_erase.mp hu).2 (mem_erase.mp hu).1)

theorem zero_coord (ht : G.t < G.s) : 0 ≤ G.P L 0 (2*G.t-G.δ) := by
  have h := G.roll_dom (f := G.P L 1) (2*G.t-G.δ) (fun _ hu he => (G.off_sign L ht hu he).2)
  rw [G.P_succ L (j := 0) L.big,show 2*G.t-G.δ-G.t=G.t-G.δ by omega,
    G.P_zero L 0 (G.second L ht).2] at h
  have z := G.low_b L (G.e1 L ht) (i := 2*G.t-G.δ) (by have := G.delta_pos ht;omega)
  linarith only [z, G.nn (2*G.t-G.δ),mul_nonpos_of_nonneg_of_nonpos (sub_nonneg.mpr G.a1.le) h]

theorem sig_bound (ht : G.t < G.s) : L.sig (G.b (2*G.t)) ≤ L.e 3 := by
  have h := G.roll_dom (f := fun j => L.sig (G.b j)) (2*G.t)
    (fun _ hu he => (G.off_sign L ht hu he).1)
  have e : roll G.U G.b (2*G.t) = 1-G.a*(1-G.a) := by
    rw [← G.first]
    have t := G.C_axis L L.big
    norm_num only [Nat.cast_ofNat] at t
    rw [C,show 2*G.t-G.t=G.t by omega] at t
    linarith
  rw [roll,← map_sum] at h
  rw [roll] at e
  rw [e,L.sig_second (G.e1 L ht) (G.e2 L ht) (G.deg3 L ht)] at h
  exact h

end Game

end Lighter

/-! Third coefficient and translate bounds. Only the lower bound on the third coefficient is needed. -/

noncomputable section

namespace Lighter

open Finset

namespace Game

variable (G : Game) (L : Law G.a)

theorem J3 (ht : G.t < G.s) {i : ℤ} (hi : i < 3*G.s) :
    G.J L i = G.X L 0 i + G.X L 1 (i-G.s) + G.X L 2 (i-2*G.s) := by
  have h := G.K_short L L.big (i := i) (by norm_num;omega)
  norm_num [sum_range_succ,G.e1 L ht,G.e2 L ht] at h
  rw [G.J_tail,h];ring

theorem UK3 (ht : G.t < G.s) {i : ℤ} (hi : i < 3*G.s) :
    roll G.U (G.K L) (i+G.s) = G.J L i + (L.e 3-1)*G.X L 2 (i-2*G.s) := by
  have h := G.UK_short L (p := 3) (G.deg3 L ht) (i := i+G.s) (by norm_num;omega)
  norm_num [sum_range_succ,G.e1 L ht,G.e2 L ht] at h
  rw [h, G.J3 L ht hi, show i+G.s-2*G.s=i-G.s by omega,
    show i+G.s-3*G.s=i-2*G.s by omega]
  ring

include L in
theorem b_two (ht : G.t < G.s) : 0 < G.b (2*G.t) := by
  simpa using G.active L (G.deg3 L ht)

theorem sig_t (ht : G.t < G.s) {u : ℤ} (hu : u ∈ G.U) (hn : u ≠ 0) :
    L.sig (G.b (G.t+u)) = 0 := by
  rcases G.weight_t (G.symmetry L ht) hu hn with e|e
  · rw [e,map_zero]
  rw [e]
  have a := L.sig_first (G.e1 L ht)
  rw [map_sub,L.sig_one,G.e1 L ht,G.e2 L ht] at a
  linarith

theorem UK_two_le (ht : G.t < G.s) : roll G.U (G.K L) (G.m+2*G.t) ≤ 0 := by
  have hs := G.symmetry L ht
  rw [G.reflect_roll hs]
  apply sum_nonpos
  intro u hu
  by_cases h : u = 0
  · rw [h,add_zero,G.K_two L ht]
  rw [G.K_eq,G.on_block (G.b_two L ht) hu,
    show 2*G.t+u-G.t=G.t+u by omega,G.sig_t L ht hu h,add_zero]
  exact sub_nonpos.mpr (G.J_bit L hs _).le

def W2 := G.P L 1 (2*G.t-2*G.δ)

theorem UK_two (ht : G.t < G.s) :
    roll G.U (G.K L) (G.m+2*G.t) =
      1-L.sig (G.b (2*G.t)) + G.P L 0 (2*G.t-G.δ) + L.e 3 * G.W2 L := by
  have h := G.sum_eq
  have hc := G.C_axis L (j := 3) (G.deg3 L ht)
  norm_num at hc
  rw [show G.m+2*G.t=3*G.t+G.s by omega,
      G.UK3 L ht (by omega), G.J3 L ht (by omega), G.X_head,hc,
      show 3*G.t-G.t=2*G.t by omega,G.X_one,G.X_P L (j := 1) L.big,
      show 3*G.t-G.s=2*G.t-G.δ by unfold δ;omega,
      show 3*G.t-2*G.s+(1:ℕ)*G.t=2*G.t-2*G.δ by unfold δ;norm_num;omega,
      W2]
  ring

theorem e3 (ht : G.t < G.s) : 1 ≤ L.e 3 := by
  have z := G.UK_two_le L ht
  rw [G.UK_two L ht] at z
  have l := G.zero_coord L ht
  have u := G.sig_bound L ht
  apply (L.int 3).pos
  by_contra! h
  have r := G.R_le L ht (i := 2*G.t) (by have := G.sum_eq;omega) (G.b_two L ht)
  rw [R,show 2*G.t-G.δ-G.δ=2*G.t-2*G.δ by omega] at r
  have q : G.W2 L ≤ 0 := by unfold W2; linarith
  linarith [mul_nonneg_of_nonpos_of_nonpos h q]

theorem W2_bound (ht : G.t < G.s) : G.W2 L ≤ 0 := by
  have z := G.UK_two_le L ht
  rw [G.UK_two L ht] at z
  by_contra! h
  have w := (G.P_whole L (2*G.t-2*G.δ) 1 L.big).pos h
  have f : L.e 3 ≤ L.e 3 * G.W2 L :=
    le_mul_of_one_le_right (zero_le_one.trans (G.e3 L ht)) w
  linarith [G.sig_bound L ht,G.zero_coord L ht]

theorem P_first (i : ℤ) (h : i < G.t+G.r) (p : i < 2*G.t) :
    G.P L 1 i = G.b (i-G.t) := by
  have z := G.P_succ L (j := 0) L.big i
  rw [G.low_P L (by omega),roll_head G.lo] at z
  · exact z
  · intro u hu hn
    apply G.P_early L L.big
    norm_num
    have := G.rmin hu hn
    omega

theorem J_shift (ht : G.t < G.s) (hm : 3*G.r ≤ G.m) :
    G.J L (2*G.t+G.r) = 1 := by
  have hs := G.symmetry L ht
  have v := G.sum_eq
  have p := G.t0
  have d : G.δ = G.s-G.t := rfl
  have b := G.low_b L (G.e1 L ht) (i := G.t+G.r-G.δ) (by omega)
  rw [G.P_first L _ (by omega) (by omega)] at b
  have x := G.early (G.t+G.r-G.δ-G.t) (by omega)
  have y : 0 ≤ G.P L 0 (G.t+G.r-G.δ) := by
    by_contra! bad
    have s := (G.P_whole L _ 0 (by have := L.big;omega)).neg bad
    linarith [G.nn (G.t+G.r-G.δ),
      mul_le_of_le_one_right (sub_nonneg.mpr G.a1.le) x.le,G.a0]
  have q := G.K_R L ht (i := G.t+G.r) (by omega)
  rw [R,G.P_first L _ (by omega) (by omega),← add_assoc,← two_mul] at q
  have c := G.K_eq L (2*G.t+G.r)
  rw [G.on_block (G.b_two L ht) G.ru,show 2*G.t+G.r-G.t=G.t+G.r by omega,
      G.sig_t L ht G.ru G.r0.ne'] at c
  apply le_antisymm (G.J_bit L hs _).le
  linarith [G.nn (G.t+G.r-G.δ-G.δ-G.t)]

end Game

end Lighter
