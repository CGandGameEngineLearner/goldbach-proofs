import Conjectures.EdgePublic.FerroTrueOrbitDensity.PulseTorus

noncomputable section
namespace FTOD.Pulse
open Filter Finset
open scoped Topology Classical

variable {r : ℕ} {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]

abbrev Obs (r : ℕ) (E : Type) [NormedAddCommGroup E] [NormedSpace ℝ E] := Loc r →ₗ[ℝ] E

def Bound (F : Obs r E) (n : ℕ) (K : ℝ) : Prop :=
  ∀ w : List (Pair r), w.length ≤ n → ‖F (word w)‖ ≤ K

def Rate (P : Op (Loc r)) (d : ℝ) : Prop :=
  ∀ {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] (F : Obs r E) (n : ℕ) (K : ℝ),
    0 ≤ K → Bound F (n+1) K → Bound (F.comp P) n (d*(n+1)*K)

def Grows (F : Obs r E) (C R : ℝ) : Prop :=
  ∀ n : ℕ, Bound F n (C*R^n)

theorem ad_bound_aux (g : ℝ) (F : Obs r E) {n : ℕ} {K : ℝ} (h : Bound F (n+1) K)
    (u w : List (Pair r)) (hw : u.length+w.length ≤ n) :
    ‖F (word u * ad g (word w))‖ ≤ 24 * |g| * w.length * K := by
  induction w generalizing u with
  | nil => simp [ad_one,word_nil]
  | cons p w ih =>
    rw [List.length_cons] at hw ⊢
    have hi := ih (u ++ [p]) (by simp; omega)
    rw [word_append,word_cons,word_nil,mul_one,mul_assoc] at hi
    have h₁ : ‖F (word u * (ad g (gen p) * word w))‖ ≤ 24 * |g| * K := by
      rw [ad_gen,smul_mul_assoc,mul_smul_comm,map_smul,norm_smul,Real.norm_eq_abs,sum_mul,
        mul_sum,map_sum,mul_comm (24:ℝ),mul_assoc]
      apply mul_le_mul_of_nonneg_left _ (abs_nonneg _)
      refine (norm_sum_le _ _).trans ?_
      calc
        _ ≤ ∑ _j : Nb, (K+K) := by
          apply sum_le_sum
          intro j _
          rw [sub_mul,mul_sub,map_sub]
          apply (norm_sub_le _ _).trans
          have aux (a b : Pair r) : ‖F (word u * (gen a * gen b * word w))‖ ≤ K := by
            simpa only [word_append,word_cons,mul_assoc] using
              h (u ++ a::b::w) (by simp only [List.length_append,List.length_cons];omega)
          exact add_le_add (aux _ _) (aux _ _)
        _ = _ := by rw [sum_const,card_univ]; norm_num [Nb]; ring
    rw [word_cons,ad_mul,mul_add,map_add,Nat.cast_add,Nat.cast_one]
    exact (norm_add_le _ _).trans ((add_le_add h₁ hi).trans (le_of_eq (by ring)))

theorem rate_ad (g : ℝ) : Rate (ad g (r := r)) (24 * |g|) := by
  intro Ftype _ _ F n K hk h w hw
  have hb := ad_bound_aux g F h [] w (by simpa)
  rw [word_nil,one_mul] at hb
  apply hb.trans
  gcongr
  exact (Nat.cast_le.mpr hw).trans (le_add_of_nonneg_right zero_le_one)

variable {P Q : Op (Loc r)} {d e : ℝ}

theorem rate_left (p : Pair r) : Rate (left p) 1 := by
  intro Ftype _ _ F n K hk h w hw
  apply (h (p::w) (by simp [hw])).trans
  nlinarith [mul_nonneg (Nat.cast_nonneg (α := ℝ) n) hk]

theorem Rate.mono (hp : Rate P d) (h : d ≤ e) : Rate P e := by
  intro Ftype _ _ F n K hk hF w hw
  apply (hp F n K hk hF w hw).trans
  gcongr

theorem Rate.plus (hp : Rate P d) (hq : Rate Q e) : Rate (P+Q) (d+e) := by
  intro Ftype _ _ F n K hk hF w hw
  rw [LinearMap.comp_apply,LinearMap.add_apply,map_add,add_mul,add_mul]
  exact (norm_add_le _ _).trans (add_le_add (hp F n K hk hF w hw) (hq F n K hk hF w hw))

theorem Rate.minus (hp : Rate P d) : Rate (-P) d := by
  intro Ftype _ _ F n K hk hF w hw
  rw [LinearMap.comp_apply,LinearMap.neg_apply,map_neg,norm_neg]
  exact hp F n K hk hF w hw

set_option synthInstance.maxHeartbeats 100000 in
theorem Rate.scale (hp : Rate P d) (c : ℝ) : Rate (show Op (Loc r) from c • P) (|c| * d) := by
  intro Ftype _ _ F n K hk hF w hw
  rw [LinearMap.comp_apply,LinearMap.smul_apply,map_smul,norm_smul,Real.norm_eq_abs,
    mul_assoc |c| d _,mul_assoc |c| (d * _) _]
  exact mul_le_mul_of_nonneg_left (hp F n K hk hF w hw) (abs_nonneg _)

variable {F : Obs r E} {C R : ℝ}

theorem Rate.iter (hp : Rate P d) (hd : 0 ≤ d) (hF : Grows F C R) (hc : 0 ≤ C) (hr : 0 ≤ R)
    (j k : ℕ) :
    Bound (F.comp (P^j)) k (C*R^k*(d*R)^j*((k+1).ascFactorial j : ℝ)) := by
  induction j generalizing k with
  | zero => simpa [Bound] using hF k
  | succ j ih =>
    have he := Nat.ascFactorial_mul_ascFactorial (k+1) 1 j
    rw [Nat.add_comm 1 j,Nat.ascFactorial_succ,Nat.ascFactorial_zero,add_zero,mul_one] at he
    have ha := hp _ k _ (by positivity) (ih (k+1))
    rw [pow_succ,← he,Nat.cast_mul,Nat.cast_add,Nat.cast_one,pow_succ]
    convert ha using 1
    ring

theorem Rate.term (hp : Rate P d) (hd : 0 ≤ d) (hF : Grows F C R) (hc : 0 ≤ C) (hr : 0 ≤ R)
    (w : List (Pair r)) (j : ℕ) :
    ‖F ((P^j) (word w))‖ ≤ (C*(2*R)^w.length)*(2*d*R)^j*(j.factorial:ℝ) := by
  apply (hp.iter hd hF hc hr j w.length w le_rfl).trans
  rw [Nat.ascFactorial_eq_factorial_mul_choose,Nat.cast_mul]
  have hh : ((w.length+j).choose j : ℝ) ≤ (2:ℝ)^(w.length+j) := by
    exact_mod_cast Nat.choose_le_two_pow _ _
  calc
    _ ≤ C*R^w.length*(d*R)^j*((j.factorial:ℝ)*2^(w.length+j)) := by gcongr
    _ = _ := by simp only [mul_pow,pow_add]; ring


theorem word_induction {A ι : Type} [Ring A] [Algebra ℝ A] (f : ι → A)
    (p : (Algebra.adjoin ℝ (Set.range f)) → Prop)
    (hw : ∀ w : List ι, p (w.map (fun i => ⟨f i,Algebra.subset_adjoin (Set.mem_range_self i)⟩)).prod)
    (ha : ∀ u v, p u → p v → p (u + v)) (hs : ∀ c : ℝ, ∀ v, p v → p (c • v))
    (v : Algebra.adjoin ℝ (Set.range f)) : p v := by
  let B := Algebra.adjoin ℝ (Set.range f)
  let g : ι → B := fun i => ⟨f i,Algebra.subset_adjoin (Set.mem_range_self i)⟩
  let q : B → Prop := fun v => ∀ w : List ι, p ((w.map g).prod * v)
  have aux (x : A) (hx : x ∈ B) : ∀ z : B, q z → q (⟨x,hx⟩ * z) := by
    induction hx using Algebra.adjoin_induction with
    | mem a h =>
      obtain ⟨i,rfl⟩ := h
      intro z hz w
      change p ((w.map g).prod * (g i * z))
      simpa only [List.map_append,List.prod_append,List.map_cons,List.map_nil,
        List.prod_cons,List.prod_nil,mul_one,mul_assoc] using hz (w ++ [i])
    | algebraMap c =>
      intro z hz w
      change p ((w.map g).prod * (algebraMap ℝ B c * z))
      rw [← Algebra.smul_def,mul_smul_comm]
      exact hs c _ (hz w)
    | add x y hx hy ix iy =>
      intro z hz w
      change p ((w.map g).prod * (((⟨x,hx⟩ : B) + ⟨y,hy⟩) * z))
      rw [add_mul,mul_add]
      exact ha _ _ (ix z hz w) (iy z hz w)
    | mul x y hx hy ix iy =>
      intro z hz
      change q (((⟨x,hx⟩ : B) * ⟨y,hy⟩) * z)
      rw [mul_assoc]
      exact ix _ (iy z hz)
  have he := aux v.val v.property 1 (fun w => by rw [mul_one];exact hw w)
  simpa using he []

theorem on_words (p : Loc r → Prop) (hw : ∀ w, p (word w))
    (ha : ∀ u v, p u → p v → p (u + v)) (hs : ∀ c : ℝ, ∀ v, p v → p (c • v))
    (v : Loc r) : p v :=
  word_induction (sw (r := r)) p hw ha hs v

def Major (d C R : ℝ) (v : Loc r) (K : ℝ) : Prop :=
  0 ≤ K ∧ ∀ {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] (F : Obs r E),
    Grows F C R → ∀ P : Op (Loc r), Rate P d → ∀ j : ℕ,
      ‖F ((P^j) v)‖ ≤ K*(2*d*R)^j*(j.factorial:ℝ)

theorem major_exists (hd : 0 ≤ d) (hc : 0 ≤ C) (hr : 0 ≤ R) (v : Loc r) :
    ∃ K, Major d C R v K := by
  apply on_words (fun v => ∃ K, Major d C R v K) _ _ _ v
  · intro w
    exact ⟨C*(2*R)^w.length,by positivity,fun F hF P hp => hp.term hd hF hc hr w⟩
  · rintro u v ⟨K,hk,hK⟩ ⟨L,hl,hL⟩
    refine ⟨K+L,add_nonneg hk hl,?_⟩
    intro E _ _ F hF P hp j
    rw [map_add,map_add,add_mul,add_mul]
    exact (norm_add_le _ _).trans (add_le_add (hK F hF P hp j) (hL F hF P hp j))
  · rintro c v ⟨K,hk,hK⟩
    refine ⟨|c| * K,by positivity,?_⟩
    intro E _ _ F hF P hp j
    rw [map_smul,map_smul,norm_smul,Real.norm_eq_abs,mul_assoc |c| K _,mul_assoc |c| (K * _) _]
    exact mul_le_mul_of_nonneg_left (hK F hF P hp j) (abs_nonneg _)

end FTOD.Pulse

end

noncomputable section
namespace FTOD.Pulse
open Matrix
open scoped Classical Matrix.Norms.L2Operator

variable {r : ℕ}

abbrev Box (r : ℕ) := lp (fun l => SpinOp (X (r+l))) ⊤

def read (r l : ℕ) : Box r →L[ℝ] SpinOp (X (r+l)) :=
  lp.evalCLM ℝ (fun i => SpinOp (X (r+i))) ⊤ l

theorem read_norm (v : Box r) (l : ℕ) : ‖read r l v‖ ≤ ‖v‖ :=
  lp.norm_apply_le_norm (by simp) v l

theorem gen_norm (p : Pair r) (l : ℕ) : ‖sw p l‖ ≤ 1 := by
  have ha : (sw p l)ᴴ = sw p l := by
    rw [conjTranspose_eq_transpose_of_trivial]
    exact FSM.T_transpose (Equiv.swap_mul_self _ _)
  have hb : sw p l * sw p l = 1 := congrFun (sw_sq p) l
  have hu := Matrix.l2_opNorm_conjTranspose_mul_self (sw p l)
  rw [ha,hb,norm_one] at hu
  nlinarith

theorem word_norm (w : List (Pair r)) (l : ℕ) : ‖(word w).val l‖ ≤ 1 := by
  induction w with
  | nil =>
    change ‖(1 : SpinOp (X (r+l)))‖ ≤ 1
    rw [norm_one]
  | cons p w ih =>
    change ‖sw p l * (word w).val l‖ ≤ 1
    exact (norm_mul_le _ _).trans ((mul_le_of_le_one_left (norm_nonneg _) (gen_norm p l)).trans ih)

theorem loc_mem (v : Loc r) : Memℓp v.val ⊤ := by
  apply on_words (fun x => Memℓp x.val ⊤) _ _ _ v
  · intro w
    exact memℓp_infty ⟨1,by rintro _ ⟨i,rfl⟩;exact word_norm w i⟩
  · intro u v hu hv
    exact hu.add hv
  · intro c v hv
    exact hv.const_smul c

def embed (r : ℕ) : Obs r (Box r) where
  toFun v := ⟨v.val,loc_mem v⟩
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

theorem read_embed (v : Loc r) (l : ℕ) : read r l (embed r v) = v.val l := rfl

theorem embed_grows (r : ℕ) : Grows (embed r) 1 1 := by
  intro n w _
  rw [one_pow,one_mul]
  exact lp.norm_le_of_forall_le zero_le_one (word_norm w)

end FTOD.Pulse

end
