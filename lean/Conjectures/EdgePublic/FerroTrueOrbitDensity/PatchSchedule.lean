import Conjectures.EdgePublic.FerroTrueOrbitDensity.PatchTail
import Conjectures.EdgePublic.FerroTrueOrbitDensity.PulseRoom
import Conjectures.EdgePublic.FerroTrueOrbitDensity.PackResidual

noncomputable section
namespace FTOD.Patch
open Filter Finset Matrix NormedSpace
open scoped Classical Matrix.Norms.L2Operator

variable {l r : ℕ} {D E : Finset (X l)} {U W : M l}
variable {F : M l →L[ℝ] M l} {g a t : ℝ}

def Red (g : ℝ) (D : Finset (X l)) (U : M l) :=
  U = 0 ∨ ∃ e ∈ internal D, ∃ a : ℝ, |a| ≤ 1 ∧ |a| ≤ g ∧ U = a • edge e

def Blue (D : Finset (X l)) (W : M l) :=
  W = 0 ∨ ∃ x ∈ D, ∃ y ∈ D, W = trans x y

def Kick (g : ℝ) (D : Finset (X l)) (W : M l) :=
  ∃ A B, Red g D A ∧ Blue D B ∧ W = A+B

def Atom (D : Finset (X l)) (W : M l) :=
  ∃ B ⊆ D, B.card ≤ 2 ∧ Supported B W ∧ ‖W‖ ≤ 1

theorem atom_zero (D : Finset (X l)) : Atom D 0 :=
  ⟨∅,empty_subset _,by simp,Supported.zero _,by simp⟩

theorem atom_swap {x y : X l} (hx : x ∈ D) (hy : y ∈ D) : Atom D (trans x y) := by
  refine ⟨{x,y},insert_subset_iff.mpr ⟨hx,singleton_subset_iff.mpr hy⟩,?_,trans_mem (by simp) (by simp),trans_norm _ _⟩
  exact (card_insert_le _ _).trans (by simp)

theorem Atom.scale (h : Atom D W) (ha : |a| ≤ 1) : Atom D (a • W) := by
  obtain ⟨B,hb,hc,hs,hn⟩ := h
  refine ⟨B,hb,hc,hs.scale _,?_⟩
  rw [norm_smul,Real.norm_eq_abs]
  exact (mul_le_of_le_one_left (norm_nonneg _) ha).trans hn

theorem Kick.atoms (h : Kick g D W) : ∃ A B, Atom D A ∧ Atom D B ∧ W = A+B := by
  obtain ⟨A,B,hA,hB,he⟩ := h
  refine ⟨A,B,?_,?_,he⟩
  · rcases hA with rfl|⟨e,he',a,ha,_,rfl⟩
    · exact atom_zero _
    exact (atom_swap ((internal_iff e).mp he').1 ((internal_iff e).mp he').2).scale ha
  · rcases hB with rfl|⟨x,hx,y,hy,rfl⟩
    · exact atom_zero _
    exact atom_swap hx hy

theorem Kick.support (h : Kick g D W) : Supported D W := by
  obtain ⟨A,B,⟨_,ha,_,hs,_⟩,⟨_,hb,_,ht,_⟩,rfl⟩ := h.atoms
  exact (hs.mono ha).add (ht.mono hb)

theorem Red.mono (h : Red g D U) (hs : D ⊆ E) : Red g E U := by
  rcases h with h|⟨e,he,hr⟩
  · exact .inl h
  obtain ⟨h₁,h₂⟩ := (internal_iff e).mp he
  exact .inr ⟨e,(internal_iff _).mpr ⟨hs h₁,hs h₂⟩,hr⟩

theorem Kick.mono (h : Kick g D W) (hs : D ⊆ E) : Kick g E W := by
  obtain ⟨A,B,hA,hB,he⟩ := h
  refine ⟨A,B,hA.mono hs,?_,he⟩
  rcases hB with h|⟨x,hx,y,hy,h⟩
  · exact .inl h
  exact .inr ⟨x,hs hx,y,hs hy,h⟩

theorem kick_zero (g : ℝ) (D : Finset (X l)) : Kick g D 0 :=
  ⟨0,0,.inl rfl,.inl rfl,(zero_add _).symm⟩

theorem allowed_kick {A : Pulse.Fam r} (h : Pulse.Allowed g A) (l : ℕ) :
    ∃ D : Finset (X (r+l)), D.card ≤ 4 ∧ Kick g D (A l) := by
  have H (W : M (r+l)) (q : Pulse.Pair r) (D : Finset (X (r+l))) (hD : D.card ≤ 2)
      (hu : Red g D W) :
      ∃ E : Finset (X (r+l)), E.card ≤ 4 ∧ Kick g E (W + Pulse.sw q l) := by
    let E := insert (q.1 l) (insert (q.2 l) D)
    have hs : D ⊆ E := by intro x hx; simp [E,hx]
    refine ⟨E,?_,W,Pulse.sw q l,hu.mono hs,.inr ⟨q.1 l,by simp [E],q.2 l,by simp [E],rfl⟩,rfl⟩
    apply (card_insert_le _ _).trans
    have := card_insert_le (q.2 l) D
    omega
  rcases h with rfl|⟨p,rfl⟩|⟨z,i,a,ha,hg,h⟩
  · exact ⟨∅,by simp,kick_zero _ _⟩
  · simpa only [zero_add] using H 0 p ∅ (by simp) (.inl rfl)
  let e : Bonds (r+l) := (z l,i)
  let D := ({e.1,FSM.tip e} : Finset (X (r+l)))
  have hD : D.card ≤ 2 := (card_insert_le _ _).trans (by simp)
  have hr : Red g D (a • edge e) :=
    .inr ⟨e,(internal_iff _).mpr ⟨by simp [D],by simp [D]⟩,a,ha,hg,rfl⟩
  rcases h with rfl|⟨q,rfl⟩
  · exact ⟨D,by omega,_,0,hr,.inl rfl,(add_zero _).symm⟩
  · exact H _ q D hD hr

theorem grow_mono (h : D ⊆ E) : grow D ⊆ grow E := by
  have ht : touch D ⊆ touch E := by
    intro e he
    exact (touch_iff e).mpr (((touch_iff e).mp he).imp (@h _) (@h _))
  exact union_subset_union (union_subset_union h (image_mono _ ht)) (image_mono _ ht)

theorem halo_incl (h : D ⊆ E) (N : ℕ) : halo D N ⊆ halo E N := by
  induction N with
  | zero => exact h
  | succ n ih => rw [halo_succ,halo_succ]; exact grow_mono ih


theorem swing_add (t : ℝ) (H U W : M l) :
    swing t H (U+W) = swing t H U + swing t H W := by
  simp only [swing,mul_add,add_mul]

theorem Kick.bound (h : Kick g D W) (ht : short g t) (S : Finset (Bonds l)) :
    ‖swing t (ham g S) W‖ ≤ Real.exp 2 * 4 := by
  have aux (A : M l) (ha : Atom D A) : ‖swing t (ham g S) A‖ ≤ Real.exp 2 * 2 := by
    obtain ⟨_,_,hd,hs,hn⟩ := ha
    apply (swing_bound (att_id l) hs hd S ht).trans
    exact mul_le_mul_of_nonneg_right (mul_le_of_le_one_right (Real.exp_pos _).le hn)
      (by norm_num)
  obtain ⟨A,B,hA,hB,rfl⟩ := h.atoms
  rw [swing_add]
  exact (norm_add_le _ _).trans ((add_le_add (aux A hA) (aux B hB)).trans_eq (by ring))

def toll (N : ℕ) := Real.exp 2 * (1/2:ℝ)^N * 8

theorem Kick.cut (h : Kick g D W) (hf : Attenuated F) (ht : short g t)
    {N : ℕ} (he : halo D N ⊆ E) :
    ‖F (swing t (ham g univ) W - swing t (ham g (internal E)) W)‖ ≤ toll N := by
  have aux (A : M l) (ha : Atom D A) :
      ‖F (swing t (ham g univ) A - swing t (ham g (internal E)) A)‖ ≤
        Real.exp 2 * (1/2:ℝ)^N * 4 := by
    obtain ⟨_,hb,hd,hs,hn⟩ := ha
    apply (swing_cut hf hs hd ht ((halo_incl hb _).trans he)).trans
    gcongr
    exact mul_le_of_le_one_right (Real.exp_pos _).le hn
  obtain ⟨A,B,hA,hB,rfl⟩ := h.atoms
  rw [swing_add,swing_add,add_sub_add_comm,map_add]
  exact (norm_add_le _ _).trans
    ((add_le_add (aux A hA) (aux B hB)).trans_eq (by unfold toll;ring))

theorem toll_small {ρ : ℝ} (h : 0 < ρ) : ∃ N, toll N ≤ ρ := by
  have he : Tendsto toll atTop (nhds 0) := by
    have hd := tendsto_pow_atTop_nhds_zero_of_lt_one (by norm_num : (0:ℝ) ≤ 1/2) (by norm_num)
    unfold toll
    simpa only [mul_zero,zero_mul] using (hd.const_mul (Real.exp 2)).mul_const 8
  exact (he.eventually (ge_mem_nhds h)).exists

def adj (P V : M l) : M l →L[ℝ] M l :=
  (ContinuousLinearMap.mul ℝ (M l)).flip V |>.comp (ContinuousLinearMap.mul ℝ (M l) P)

theorem adj_apply (P V X : M l) : adj P V X = P * X * V := rfl

section Blend
open Pack
variable {J : Type} [DecidableEq J] {I : Finset J} {T : ℝ}
    {V P : J → ℝ → M l}

def exactGen (g T : ℝ) (Z : J → ℝ → M l) (i : J) (t : ℝ) :=
  swing (T-t) (ham g univ) (Z i t)

def cutGen (g T : ℝ) (Z : J → ℝ → M l) (E : J → Finset (X l)) (i : J) (t : ℝ) :=
  swing (T-t) (ham g (internal (E i))) (Z i t)

theorem residual {D E : J → Finset (X l)} {N : ℕ} {Z : J → ℝ → M l}
    (hs : short g T) (he : ∀ i ∈ I, halo (D i) N ⊆ E i)
    (hd : ∀ i ∈ I, ∀ j ∈ I, i ≠ j → Disjoint (E i) (E j))
    (hz : ∀ i ∈ I, ∀ t ∈ Set.Ico 0 T, Kick g (D i) (Z i t))
    (c : Pack.Local I T (cutGen g T Z E) V P)
    (hp : ∀ i ∈ I, ∀ t ∈ Set.Ico 0 T, Supported (E i) (P i t))
    (t : ℝ) (ht : t ∈ Set.Ico 0 T) (i : J) (hi : i ∈ I) :
    ‖linear I.toList P t * (exactGen g T Z i t - cutGen g T Z E i t) *
      linear I.toList.reverse V t‖ ≤ toll N := by
  have hq : short g (T-t) := by
    apply le_trans _ hs
    rw [abs_of_pos (sub_pos.mpr ht.2),abs_of_pos (ht.1.trans_lt ht.2)]
    exact mul_le_mul_of_nonneg_right (sub_le_self _ ht.1) (by positivity)
  have ha : Attenuated (adj (linear I.toList P t) (linear I.toList.reverse V t)) :=
    c.supported_list hd ht (fun i h => hp i h t ht)
  exact (hz i hi t ht).cut ha hq (he i hi)

end Blend
end FTOD.Patch

end

noncomputable section
namespace FTOD.Patch
open Filter Finset Matrix NormedSpace
open scoped Classical Matrix.Norms.L2Operator

abbrev Plan (l : ℕ) := List (ℝ × M l)
variable {r l : ℕ} {g t τ ε : ℝ}

def duration (p : Plan l) := (p.map Prod.fst).sum
def run (H : M l) (p : Plan l) := (p.map (fun a => exp (a.1 • (H+a.2)))).prod

def Legal (g : ℝ) (D : Finset (X l)) (p : Plan l) :=
  ∀ x ∈ p, 0 ≤ x.1 ∧ Kick g D x.2

theorem Legal.mono {D E : Finset (X l)} {p : Plan l} (h : Legal g D p)
    (hde : D ⊆ E) : Legal g E p :=
  fun a ha => ⟨(h a ha).1,(h a ha).2.mono hde⟩

theorem Legal.snoc {D : Finset (X l)} {p : Plan l} (h : Legal g D p)
    {s : ℝ} {W : M l} (hs : 0 ≤ s) (hw : Kick g D W) : Legal g D (p ++ [(s,W)]) := by
  intro a ha
  rcases List.mem_append.mp ha with h'|h'
  · exact h _ h'
  rw [List.mem_singleton.mp h']
  exact ⟨hs,hw⟩

theorem run_snoc (H : M l) (p : Plan l) (s : ℝ) (W : M l) :
    run H (p ++ [(s,W)]) = run H p * exp (s • (H+W)) := by simp [run]

theorem duration_snoc (p : Plan l) (s : ℝ) (W : M l) :
    duration (p ++ [(s,W)]) = duration p + s := by simp [duration]

theorem program {A : Pulse.Fam r} (h : Pulse.Route r g t A) :
    ∃ K : ℕ, ∀ l, ∃ D : Finset (X (r+l)), D.card ≤ K ∧ ∃ p : Plan (r+l),
      Legal g D p ∧ duration p = t ∧ run (ham g univ) p = A l := by
  induction h with
  | idle =>
    refine ⟨0,fun l => ⟨∅,le_rfl,[],?_,rfl,rfl⟩⟩
    simp [Legal]
  | @next A u h s hs W hw ih =>
    obtain ⟨K,hK⟩ := ih
    refine ⟨K+4,fun l => ?_⟩
    obtain ⟨D,hD,p,hp,hd,he⟩ := hK l
    obtain ⟨E,hE,hW⟩ := allowed_kick hw l
    refine ⟨D ∪ E,(card_union_le D E).trans (Nat.add_le_add hD hE),p ++ [(s,W l)],
      (hp.mono subset_union_left).snoc hs (hW.mono subset_union_right),?_,?_⟩
    · rw [duration_snoc,hd]
    · rw [run_snoc,he]
      rfl

theorem program_for {v : Pulse.Box r} (hv : v ∈ Pulse.Controls r g τ) :
    ∃ K : ℕ, ∀ l, ∃ D : Finset (X (r+l)), D.card ≤ K ∧ ∃ p : Plan (r+l),
      Legal g D p ∧ duration p = τ ∧
      run (ham g univ) p * exp ((-τ) • ham g univ) = 1 + Pulse.read r l v := by
  obtain ⟨t,A,hA,ht,he⟩ := hv
  obtain ⟨K,hK⟩ := program hA
  refine ⟨K,fun l => ?_⟩
  obtain ⟨D,hD,p,hp,hd,hu⟩ := hK l
  refine ⟨D,hD,p ++ [(τ-t,0)],hp.snoc (sub_nonneg.mpr ht) (kick_zero _ _),?_,?_⟩
  · rw [duration_snoc,hd]; ring
  rw [run_snoc,hu,add_zero,mul_assoc,← Matrix.exp_add_of_commute _ _
    (((Commute.refl _).smul_left _).smul_right _),← add_smul,
    show τ-t + -τ = -t by ring,he,add_sub_cancel]
  rfl

theorem uniform_program (m : Pulse.Mixture (Pulse.Controls r g τ) (Pulse.target r) ε) :
    ∃ K : ℕ, ∀ l, ∃ D : Finset (X (r+l)), boxSites r (r+l) ⊆ D ∧ D.card ≤ K ∧
      ∃ p : m.ι → Plan (r+l), ∀ i, Legal g D (p i) ∧ duration (p i) = τ ∧
        run (ham g univ) (p i) * exp ((-τ) • ham g univ) = 1 + m.increment l i := by
  let _ := m.index
  choose K hK using fun i => program_for (m.valid i)
  refine ⟨V r + ∑ i, K i,fun l => ?_⟩
  choose D hD P hP hd he using fun i => hK i l
  refine ⟨boxSites r (r+l) ∪ univ.biUnion D,subset_union_left,?_,P,fun i =>
    ⟨(hP i).mono (fun _ h => mem_union_right _ (mem_biUnion.mpr ⟨i,mem_univ _,h⟩)),hd i,he i⟩⟩
  apply (card_union_le _ _).trans
  rw [boxSites_card (Nat.le_add_right r l)]
  exact Nat.add_le_add_left (card_biUnion_le.trans (sum_le_sum fun i _ => hD i)) _

end FTOD.Patch

end

noncomputable section
namespace FTOD.Patch
open Pack Finset
open scoped Classical Matrix.Norms.L2Operator

variable {l : ℕ} {g T t : ℝ} {A V P : ℝ → M l}

theorem restrictTime (h : Evolution T A V P) (ht : t ≤ T) : Evolution t A V P :=
  ⟨h.fc.mono (Set.Icc_subset_Icc le_rfl ht),h.bc.mono (Set.Icc_subset_Icc le_rfl ht),
    fun _ hx => h.fd _ (Set.Ico_subset_Ico_right ht hx),
    fun _ hx => h.bd _ (Set.Ico_subset_Ico_right ht hx),
    fun _ hx => h.inv _ (Set.Icc_subset_Icc le_rfl ht hx)⟩

theorem evolution_small (h : Evolution T A V P) (hP : P T = 1)
    {K : ℝ} (hk : 0 ≤ K) (hK : ∀ u ∈ Set.Ico 0 T, ‖A u‖ ≤ K)
    (hb : 4*K*T ≤ 1) (ht : t ∈ Set.Ico 0 T) : ‖P t‖ * ‖V t‖ ≤ Real.exp 1 := by
  have hT := ht.1.trans ht.2.le
  have h₀ := h.growth hT hK
  have h₁ := (restrictTime h ht.2.le).growth ht.1
    (fun u hu => hK u (Set.Ico_subset_Ico_right ht.2.le hu))
  have hv : V T = 1 := by simpa only [hP,mul_one] using h.inv T (Set.right_mem_Icc.mpr hT)
  rw [hP,hv,one_mul,mul_one] at h₀
  have hp := h.inv' 0 (Set.left_mem_Icc.mpr hT)
  have h₂ : ‖P t‖ ≤ Real.exp (K*T) * Real.exp (K*t) := by
    have hh := (norm_mul_le (P 0) (V 0 * P t)).trans
      (mul_le_mul h₀.1 h₁.2 (norm_nonneg _) (Real.exp_pos _).le)
    rwa [← mul_assoc,hp,one_mul] at hh
  have h₃ : ‖V t‖ ≤ Real.exp (K*t) * Real.exp (K*T) := by
    have hh := (norm_mul_le (V t * P 0) (V 0)).trans
      (mul_le_mul h₁.1 h₀.2 (norm_nonneg _) (Real.exp_pos _).le)
    rwa [mul_assoc,hp,mul_one] at hh
  apply (mul_le_mul h₂ h₃ (norm_nonneg _) (by positivity)).trans
  rw [← Real.exp_add,← Real.exp_add,← Real.exp_add,Real.exp_le_exp]
  linarith [mul_le_mul_of_nonneg_left ht.2.le hk]

theorem tiny_time (g : ℝ) :
    ∃ T : ℝ, 0 < T ∧ T ≤ 1/2 ∧ short g T ∧ 4*(Real.exp 2 * 4)*T ≤ 1 := by
  let t := min (1/2:ℝ) (min (1/(1+48 * |g| * Real.exp 2)) (1/(16*Real.exp 2)))
  have ht : 0 < t := by unfold t; positivity
  have h₁ := (le_div_iff₀ (by positivity : 0 < 1+48 * |g| * Real.exp 2)).mp
    (show t ≤ 1/(1+48 * |g| * Real.exp 2) from (min_le_right _ _).trans (min_le_left _ _))
  have h₂ := (le_div_iff₀ (by positivity : 0 < 16*Real.exp 2)).mp
    (show t ≤ 1/(16*Real.exp 2) from (min_le_right _ _).trans (min_le_right _ _))
  refine ⟨t,ht,min_le_left _ _,?_,by linarith⟩
  unfold short
  rw [abs_of_pos ht]
  linarith

theorem short.tail (h : short g T) (ht : t ∈ Set.Ico 0 T) : short g (T-t) := by
  apply le_trans _ h
  rw [abs_of_pos (sub_pos.mpr ht.2),abs_of_pos (ht.1.trans_lt ht.2)]
  exact mul_le_mul_of_nonneg_right (sub_le_self _ ht.1) (by positivity)

theorem swing_mem {D : Finset (X l)} {Y W : M l} (hy : Supported D Y) (hw : Supported D W)
    (t : ℝ) : Supported D (swing t Y W) := by
  have hn : Supported D (-Y) := by simpa using hy.scale (-1)
  exact (((hy.scale _).exp).mul hw).mul (hn.scale _).exp

section
variable {J : Type} [DecidableEq J] {I : Finset J} {D E : J → Finset (X l)}
    {N : ℕ} {Z Y R : J → ℝ → M l}

omit [DecidableEq J] in
theorem cut_local (hs : short g T) (hb : 4*(Real.exp 2 * 4)*T ≤ 1)
    (he : ∀ i ∈ I, D i ⊆ E i)
    (hd : ∀ i ∈ I, ∀ j ∈ I, i ≠ j → Disjoint (E i) (E j))
    (hz : ∀ i ∈ I, ∀ t ∈ Set.Ico 0 T, Kick g (D i) (Z i t))
    (hr : ∀ i ∈ I, ∀ t ∈ Set.Ico 0 T, Supported (E i) (R i t))
    (hy : ∀ i ∈ I, ∀ t ∈ Set.Ico 0 T, Supported (E i) (Y i t))
    (hev : ∀ i ∈ I, Evolution T (cutGen g T Z E i) (Y i) (R i))
    (ht : ∀ i ∈ I, R i T = 1) :
    Pack.Local I T (cutGen g T Z E) Y R := by
  have hw (i : J) (hi : i ∈ I) (u : ℝ) (hu : u ∈ Set.Ico 0 T) :
      Supported (E i) (cutGen g T Z E i u) :=
    swing_mem (ham_mem _ _) ((hz i hi u hu).support.mono (he i hi)) _
  refine ⟨hev,ht,?_,?_,?_,?_,?_⟩
  · intro i hi u hu
    exact evolution_small (hev i hi) (ht i hi) (by positivity)
      (fun v hv => (hz i hi v hv).bound (hs.tail hv) _) hb hu
  · exact fun i hi j hj hn u hu => (hr i hi u hu).commute (hr j hj u hu) (hd i hi j hj hn)
  · exact fun i hi j hj hn u hu => (hr i hi u hu).commute (hy j hj u hu) (hd i hi j hj hn)
  · exact fun i hi j hj hn u hu => (hr i hi u hu).commute (hw j hj u hu) (hd i hi j hj hn)
  · exact fun i hi j hj hn u hu => (hy i hi u hu).commute (hw j hj u hu) (hd i hi j hj hn)

theorem schedule_of_paths {S : J → M l} {F B : ℝ → M l} {W : M l} {v : ℝ}
    (hT : 0 ≤ T) (hT' : T ≤ 1) (hs : short g T) (hb : 4*(Real.exp 2 * 4)*T ≤ 1)
    (hv : toll N ≤ v) (he : ∀ i ∈ I, halo (D i) N ⊆ E i)
    (hd : ∀ i ∈ I, ∀ j ∈ I, i ≠ j → Disjoint (E i) (E j))
    (hz : ∀ i ∈ I, ∀ t ∈ Set.Ico 0 T, Kick g (D i) (Z i t))
    (hr : ∀ i ∈ I, ∀ t ∈ Set.Ico 0 T, Supported (E i) (R i t))
    (hy : ∀ i ∈ I, ∀ t ∈ Set.Ico 0 T, Supported (E i) (Y i t))
    (hev : ∀ i ∈ I, Evolution T (cutGen g T Z E i) (Y i) (R i))
    (ht : ∀ i ∈ I, R i T = 1)
    (ho : ∀ i ∈ I, R i 0 = 1 + S i)
    (hx : Evolution T (aggregate I (exactGen g T Z)) F B) (h₀ : F 0 = 1) (h₁ : F T = W) :
    Nonempty (Schedule I W S v) := by
  have hi (i : J) (h : i ∈ I) : D i ⊆ E i :=
    (halo_mono _ (Nat.zero_le N)).trans (he i h)
  have c := cut_local hs hb hi hd hz hr hy hev ht
  exact ⟨⟨T,hT,hT',_,_,_,_,_,_,c,hx,h₀,h₁,ho,
    fun t h i j => (residual hs he hd hz c hr t h i j).trans hv⟩⟩

end
end FTOD.Patch

end
