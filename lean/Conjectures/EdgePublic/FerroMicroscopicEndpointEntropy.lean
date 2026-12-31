import Mathlib
import Conjectures.EdgePublic.FerroDiffusiveSpinDeficit
/- 微观端点熵：切片对数 Sobolev 分块上界，反向超压缩下界。热核引理来自已验证模块 FerroDiffusiveSpinDeficit。 -/
section
namespace FDD
open Matrix
variable {n:Type} [Fintype n] [DecidableEq n]
lemma hk_equiv (A:Matrix n n ℝ) (ρ:n ≃ n) (h:∀ i j, A (ρ i) (ρ j) = A i j) (t:ℝ) (i j:n) :
  hk A t (ρ i) (ρ j) = hk A t i j:=by
 have hm:∀ m:ℕ, ∀ i j, (((-t) • A)^m) (ρ i) (ρ j) = (((-t) • A)^m) i j:=by
  intro m
  induction m with
  | zero => intro i j; simp [Matrix.one_apply]
  | succ m ih =>
   intro i j
   rw [pow_succ, Matrix.mul_apply, Matrix.mul_apply, <-ρ.sum_comp]
   exact Finset.sum_congr rfl fun k _ => by rw [ih, Matrix.smul_apply, Matrix.smul_apply, h]
 have h1:=hk_hasSum A t (ρ i) (ρ j)
 simp only [hm] at h1
 exact h1.unique (hk_hasSum A t i j)
lemma quad_diag (U:Matrix n n ℝ) (d:n->ℝ) (x:n->ℝ) :
  x ⬝ᵥ ((U * diagonal d * Uᵀ) *ᵥ x) = ∑ i, d i * ((Uᵀ *ᵥ x) i)^2:=by
 rw [<-mulVec_mulVec, <-mulVec_mulVec, dotProduct_mulVec, <-mulVec_transpose]
 simp only [dotProduct, mulVec_diagonal]
 exact Finset.sum_congr rfl fun i _ => by ring
end FDD
end
section
namespace FME
open Finset (sum_mul sum_le_sum single_le_sum sum_nonneg sum_comm sum_eq_zero_iff_of_nonneg sum_eq_zero sum_sub_distrib sum_div mul_sum sum_congr sum_add_distrib sum_product card_product mem_sigma mem_powersetCard card_erase_of_mem notMem_erase mem_insert_self insert_erase erase_insert mem_sdiff sum_image disjoint_left mem_image sum_const mem_erase mem_insert card_powersetCard card_eq_zero mem_range mem_product mem_filter mem_powerset empty_union union_empty inter_subset_right mem_union mem_inter induction_on prod_insert mem_univ card_univ prod_const mem_Icc subset_univ sum_le_sum_of_subset_of_nonneg sum_neg_distrib sum_pos card_range mem_coe card_le_card prod_congr prod_nonneg prod_le_prod₀ prod_mul_distrib card_le_univ)
open Real (log log_le_sub_one_of_pos log_div log_le_log log_mul log_pow exp exp_zero exp_pos rpow_pos_of_pos mul_rpow rpow_natCast rpow_mul log_rpow norm_eq_abs dist_eq)
open Finset
noncomputable def ent {α:Type} (s:Finset α) (g:α->ℝ):ℝ:=
 ∑ a∈s, g a * log (g a) - (∑ a∈s, g a) * log (∑ a∈s, g a) + (∑ a∈s, g a) * log s.card
lemma gibbs {a b:ℝ} (ha:0<=a) (hb:0<=b) (h:b = 0->a = 0) :
  a * log b - a * log a<=b - a:=by
 rcases ha.eq_or_lt with rfl | ha
 . simpa using hb
 have hb:0 < b:=lt_of_le_of_ne hb fun h0 => ha.ne' (h h0.symm)
 have h1:=log_le_sub_one_of_pos (div_pos hb ha)
 rw [log_div hb.ne' ha.ne'] at h1
 have h2:=mul_le_mul_of_nonneg_left h1 ha.le
 have h3:a * (b/a - 1) = b - a:=by field_simp
 rw [h3] at h2; linarith
lemma ent_triv {α:Type} (s:Finset α) (g:α->ℝ) (hg:∀ a, 0<=g a) :
  ent s g<=(∑ a∈s, g a) * log s.card:=by
 unfold ent
 have:∑ a∈s, g a * log (g a)<=(∑ a∈s, g a) * log (∑ a∈s, g a):=by
  rw [sum_mul]
  refine sum_le_sum fun a ha => ?_
  rcases (hg a).eq_or_lt with h | h
  . rw [<-h]; simp
  . exact mul_le_mul_of_nonneg_left (log_le_log h (single_le_sum (f:=g) (fun _ _ => hg _) ha)) h.le
 linarith
lemma ent_prod {α β:Type} (s:Finset α) (t:Finset β) (g:α->β->ℝ) (hg:∀ a b, 0<=g a b) :
  ent (s ×ˢ t) (fun q => g q.1 q.2)<=∑ a∈s, ent t (g a) + ∑ b∈t, ent s (fun a => g a b):=by
 classical
 by_cases h0:(s ×ˢ t).Nonempty
 swap
 . rw [Finset.not_nonempty_iff_eq_empty] at h0
   rcases Finset.product_eq_empty.mp h0 with h | h <;> subst h <;> simp [ent]
 obtain ⟨hs, ht⟩:=Finset.nonempty_product.mp h0
 have hs':(s.card:ℝ) ≠ 0:=by exact_mod_cast hs.card_pos.ne'
 have ht':(t.card:ℝ) ≠ 0:=by exact_mod_cast ht.card_pos.ne'
 set G:=∑ a∈s, ∑ b∈t, g a b with hG
 let r:=fun a => ∑ b∈t, g a b
 let c:=fun b => ∑ a∈s, g a b
 have hr:∀ a, 0<=r a:=fun a => sum_nonneg fun _ _ => hg _ _
 have hc:∀ b, 0<=c b:=fun b => sum_nonneg fun _ _ => hg _ _
 have hGc:G = ∑ b∈t, c b:=sum_comm
 have hG0:0<=G:=sum_nonneg fun a _ => hr a
 have key:∑ a∈s, r a * log (r a) + ∑ b∈t, c b * log (c b) - G * log G <=
   ∑ a∈s, ∑ b∈t, g a b * log (g a b):=by
  rcases hG0.eq_or_lt with h | h
  . have h1:∀ a∈s, r a = 0:=(sum_eq_zero_iff_of_nonneg fun a _ => hr a).mp h.symm
    have h2:∀ b∈t, c b = 0:=(sum_eq_zero_iff_of_nonneg fun a _ => hc a).mp (hGc ▸ h.symm)
    have h3:∀ a∈s, ∀ b∈t, g a b = 0:=fun a ha =>
     (sum_eq_zero_iff_of_nonneg fun b _ => hg a b).mp (h1 a ha)
    rw [sum_eq_zero fun a ha => by rw [h1 a ha]; simp, sum_eq_zero fun a ha => by rw [h2 a ha]; simp,
     sum_eq_zero fun a ha => sum_eq_zero fun b hb => by rw [h3 a ha b hb]; simp, <-h]; simp
  have h1:∀ a∈s, ∀ b∈t, g a b * (log (r a) + log (c b) - log G) - g a b * log (g a b) <=
    r a * c b / G - g a b:=by
   intro a ha b hb
   have h5:g a b<=r a:=single_le_sum (f:=fun b => g a b) (fun _ _ => hg _ _) hb
   have h6:g a b<=c b:=single_le_sum (f:=fun a => g a b) (fun _ _ => hg _ _) ha
   rcases (hg a b).eq_or_lt with h7 | h7
   . rw [<-h7]; simp only [zero_mul, sub_zero]; exact div_nonneg (mul_nonneg (hr a) (hc b)) h.le
   have h8:=h7.trans_le h5
   have h9:=h7.trans_le h6
   have:=gibbs h7.le (div_pos (mul_pos h8 h9) h).le (fun h => absurd h (div_pos (mul_pos h8 h9) (by assumption)).ne')
   rwa [log_div (mul_pos h8 h9).ne' h.ne', log_mul h8.ne' h9.ne'] at this
  have h2:=sum_le_sum fun a ha => sum_le_sum fun b hb => h1 a ha b hb
  have h3:∑ a∈s, ∑ b∈t, (r a * c b / G - g a b) = 0:=by
   simp only [sum_sub_distrib]
   have:∑ a∈s, ∑ b∈t, r a * c b / G = G:=by
    simp only [<-sum_div, <-mul_sum, <-sum_mul]
    rw [<-hGc]; change G * G / G = G; field_simp
   rw [this, sub_self]
  rw [h3] at h2
  have h4:∑ a∈s, ∑ b∈t, (g a b * (log (r a) + log (c b) - log G) - g a b * log (g a b)) =
    ∑ a∈s, r a * log (r a) + ∑ b∈t, c b * log (c b) - G * log G -
     ∑ a∈s, ∑ b∈t, g a b * log (g a b):=by
   have e1:∑ a∈s, ∑ b∈t, g a b * log (c b) = ∑ b∈t, c b * log (c b):=by
    rw [sum_comm]; exact sum_congr rfl fun b _ => by rw [<-sum_mul]
   have e2:∑ a∈s, ∑ b∈t, g a b * log (r a) = ∑ a∈s, r a * log (r a):=
    sum_congr rfl fun a _ => by rw [<-sum_mul]
   have e3:∑ a∈s, ∑ b∈t, g a b * log G = G * log G:=by simp only [<-sum_mul]; rfl
   simp only [sum_sub_distrib, mul_sub, mul_add, sum_add_distrib, e1, e2, e3]
  rw [h4] at h2; linarith
 unfold ent
 rw [sum_product, sum_product, card_product, Nat.cast_mul, log_mul hs' ht']
 simp only [sum_add_distrib, sum_sub_distrib]
 rw [sum_comm (s:=t) (t:=s)]
 rw [<-sum_mul (s:=s), <-sum_mul (s:=t)]
 change _ - G * log G + G * _<=_ - ∑ a∈s, r a * log (r a) + G * _ + (_ - ∑ b∈t, c b * log (c b) + (∑ b∈t, c b) * _)
 rw [<-hGc]; linarith
section slice
variable {α:Type} [DecidableEq α]
lemma R1 (S:Finset α) (p:ℕ) (Φ:α->Finset α->ℝ) :
  ∑ A∈S.powersetCard (p+1), ∑ x∈A, Φ x A = ∑ x∈S, ∑ A∈(S.erase x).powersetCard p, Φ x (insert x A):=by
 rw [Finset.sum_sigma', Finset.sum_sigma']
 refine Finset.sum_bij' (fun q _ => ⟨q.2, q.1.erase q.2⟩) (fun q _ => ⟨insert q.1 q.2, q.1⟩) ?_ ?_ ?_ ?_ ?_
 . rintro ⟨A, x⟩ h
   simp only [mem_sigma, mem_powersetCard] at h ⊢
   exact ⟨h.1.1 h.2, Finset.erase_subset_erase _ h.1.1, by rw [card_erase_of_mem h.2, h.1.2]; rfl⟩
 . rintro ⟨x, A⟩ h
   simp only [mem_sigma, mem_powersetCard] at h ⊢
   have hx:x ∉ A:=fun hx => notMem_erase x S (h.2.1 hx)
   exact ⟨⟨Finset.insert_subset h.1 (h.2.1.trans (Finset.erase_subset _ _)), by rw [Finset.card_insert_of_notMem hx, h.2.2]⟩,
    mem_insert_self _ _⟩
 . rintro ⟨A, x⟩ h
   simp only [mem_sigma] at h
   simp only [insert_erase h.2]
 . rintro ⟨x, A⟩ h
   simp only [mem_sigma, mem_powersetCard] at h
   have hx:x ∉ A:=fun hx => notMem_erase x S (h.2.1 hx)
   simp only [erase_insert hx]
 . rintro ⟨A, x⟩ h
   simp only [mem_sigma] at h
   simp only [insert_erase h.2]
lemma R2 (S:Finset α) (p:ℕ) (Φ:α->Finset α->ℝ) :
  ∑ A∈S.powersetCard p, ∑ y∈S \ A, Φ y A = ∑ y∈S, ∑ A∈(S.erase y).powersetCard p, Φ y A:=by
 refine Finset.sum_comm' fun A y => ?_
 simp only [mem_powersetCard, mem_sdiff, Finset.subset_erase]
 tauto
lemma split1 (S:Finset α) (p:ℕ) {x:α} (hx:x∈S) (F:Finset α->ℝ) :
  ∑ A∈S.powersetCard (p+1), F A = ∑ A∈(S.erase x).powersetCard (p+1), F A +
   ∑ A∈(S.erase x).powersetCard p, F (insert x A):=by
 conv_lhs => rw [<-insert_erase hx]
 rw [Finset.powersetCard_succ_insert (notMem_erase x S), Finset.sum_union, sum_image]
 . intro A hA B hB h
   have h1:x ∉ A:=fun h => notMem_erase x S ((mem_powersetCard.mp hA).1 h)
   have h2:x ∉ B:=fun h => notMem_erase x S ((mem_powersetCard.mp hB).1 h)
   rw [<-erase_insert h1, <-erase_insert h2]; exact congrArg (fun C => C.erase x) h
 . rw [disjoint_left]
   intro A hA hB
   obtain ⟨B, _, rfl⟩:=mem_image.mp hB
   exact notMem_erase x S ((mem_powersetCard.mp hA).1 (mem_insert_self _ _))
lemma offdiag (T:Finset α) (θ:α->ℝ):∑ x∈T, ∑ b∈T.erase x, θ b = ((T.card:ℝ) - 1) * ∑ b∈T, θ b:=by
 rw [sum_congr rfl fun x hx => Finset.sum_erase_eq_sub (f:=θ) hx, sum_sub_distrib, sum_const,
  nsmul_eq_mul]; ring
noncomputable def Dsl (S:Finset α) (p:ℕ) (f:Finset α->ℝ):ℝ:=
 ∑ A∈S.powersetCard p, ∑ x∈A, ∑ y∈S \ A, (f A - f (insert y (A.erase x)))^2
lemma Dsl_nonneg (S:Finset α) (p:ℕ) (f:Finset α->ℝ):0<=Dsl S p f:=
 sum_nonneg fun _ _ => sum_nonneg fun _ _ => sum_nonneg fun _ _ => sq_nonneg _
noncomputable def Dx (S:Finset α) (p:ℕ) (f:Finset α->ℝ) (x:α):ℝ:=
 ∑ A∈(S.erase x).powersetCard p, ∑ y∈(S.erase x) \ A, (f (insert x A) - f (insert y A))^2
lemma sum_Dx (S:Finset α) (p:ℕ) (f:Finset α->ℝ):∑ x∈S, Dx S p f x = Dsl S (p+1) f:=by
 unfold Dsl Dx
 rw [R1 S p fun x A => ∑ y∈S \ A, (f A - f (insert y (A.erase x)))^2]
 refine sum_congr rfl fun x _ => sum_congr rfl fun A hA => ?_
 have hx:x ∉ A:=fun h => notMem_erase x S ((mem_powersetCard.mp hA).1 h)
 rw [erase_insert hx]
 refine sum_congr ?_ fun _ _ => rfl
 ext z; simp only [mem_sdiff, mem_erase, mem_insert]; tauto
lemma sum_D0 (S:Finset α) (p:ℕ) (f:Finset α->ℝ) (hp:p<=S.card) :
  ∑ x∈S, Dsl (S.erase x) p f = ((S.card:ℝ) - p - 1) * Dsl S p f:=by
 unfold Dsl
 rw [<-R2 S p fun x A => ∑ a∈A, ∑ b∈(S.erase x) \ A, (f A - f (insert b (A.erase a)))^2, mul_sum]
 refine sum_congr rfl fun A hA => ?_
 obtain ⟨h1, h2⟩:=mem_powersetCard.mp hA
 rw [sum_comm, mul_sum]
 refine sum_congr rfl fun a _ => ?_
 have e:∀ x, (S.erase x) \ A = (S \ A).erase x:=by
  intro x; ext z; simp only [mem_sdiff, mem_erase]; tauto
 simp only [e]
 rw [offdiag, Finset.card_sdiff_of_subset h1, h2, Nat.cast_sub hp]
lemma sum_D1 (S:Finset α) (p:ℕ) (f:Finset α->ℝ) :
  ∑ x∈S, Dsl (S.erase x) p (fun A => f (insert x A)) = (p:ℝ) * Dsl S (p+1) f:=by
 unfold Dsl
 have h:∑ x∈S, ∑ A∈(S.erase x).powersetCard p, ∑ a∈A, ∑ b∈(S.erase x) \ A,
   (f (insert x A) - f (insert x (insert b (A.erase a))))^2 =
   ∑ x∈S, ∑ A∈(S.erase x).powersetCard p, (fun x A => ∑ a∈A.erase x, ∑ b∈S \ A,
    (f A - f (insert b (A.erase a)))^2) x (insert x A):=by
  refine sum_congr rfl fun x _ => sum_congr rfl fun A hA => ?_
  have hx:x ∉ A:=fun h => notMem_erase x S ((mem_powersetCard.mp hA).1 h)
  beta_reduce
  rw [erase_insert hx]
  refine sum_congr rfl fun a ha => ?_
  have hax:a ≠ x:=fun h => hx (h ▸ ha)
  refine sum_congr ?_ fun b _ => ?_
  . ext z; simp only [mem_sdiff, mem_erase, mem_insert]; tauto
  . rw [Finset.erase_insert_of_ne hax.symm, Finset.insert_comm]
 rw [h]
 refine (R1 S p (fun x A => ∑ a∈A.erase x, ∑ b∈S \ A, (f A - f (insert b (A.erase a)))^2)).symm.trans ?_
 rw [mul_sum]
 refine sum_congr rfl fun A hA => ?_
 rw [offdiag, (mem_powersetCard.mp hA).2]; push_cast; ring
lemma two_pt (S:Finset α) (p:ℕ) (f:Finset α->ℝ) {x:α} (hx:x∈S) (hp:p+1 < S.card) :
  ent (S.powersetCard (p+1)) (fun A => f A^2)<=ent ((S.erase x).powersetCard (p+1)) (fun A => f A^2) +
   ent ((S.erase x).powersetCard p) (fun A => f (insert x A)^2) +
   2 * (1/((p:ℝ)+1) + 1/((S.card:ℝ)-(p+1))) * Dx S p f x:=by
 unfold ent
 rw [split1 S p hx, split1 S p hx]
 simp only [card_powersetCard, card_erase_of_mem hx]
 obtain ⟨n, hn⟩:∃ n, S.card = n+1:=⟨S.card-1, by omega⟩
 rw [hn] at hp ⊢
 simp only [Nat.add_sub_cancel]
 set G0:=∑ A∈(S.erase x).powersetCard (p+1), f A^2
 set G1:=∑ A∈(S.erase x).powersetCard p, f (insert x A)^2
 set D:=Dx S p f x with hD
 have hG0:0<=G0:=sum_nonneg fun _ _ => sq_nonneg _
 have hG1:0<=G1:=sum_nonneg fun _ _ => sq_nonneg _
 have hD0:0<=D:=sum_nonneg fun _ _ => sum_nonneg fun _ _ => sq_nonneg _
 have hN1:(0:ℝ) < n.choose p:=by exact_mod_cast Nat.choose_pos (by omega)
 have hN0:(0:ℝ) < n.choose (p+1):=by exact_mod_cast Nat.choose_pos (by omega)
 have hNN:((n+1).choose (p+1):ℝ) = n.choose p + n.choose (p+1):=by rw [Nat.choose_succ_succ]; push_cast; ring
 have hk:(0:ℝ) < (p:ℝ)+1:=by positivity
 have hr:(0:ℝ) < ((n+1:ℕ):ℝ) - ((p:ℝ)+1):=by
  have:((p+1:ℕ):ℝ) < ((n+1:ℕ):ℝ):=by exact_mod_cast hp
  push_cast at this ⊢; linarith
 have hM:(n.choose (p+1):ℝ) * ((p:ℝ)+1) = n.choose p * (((n+1:ℕ):ℝ) - ((p:ℝ)+1)):=by
  have:=Nat.choose_succ_right_eq n p
  have h2:((n - p:ℕ):ℝ) = n - p:=Nat.cast_sub (by omega)
  have h3:(n.choose (p+1):ℝ) * ((p:ℝ)+1) = n.choose p * ((n-p:ℕ):ℝ):=by exact_mod_cast this
  rw [h3, h2]; push_cast; ring
 rw [hNN]
 set k:=(p:ℝ)+1
 set r:=((n+1:ℕ):ℝ) - k
 set N1:=(n.choose p:ℝ)
 set N0:=(n.choose (p+1):ℝ)
 have hcard:(S.erase x).card = n:=by rw [card_erase_of_mem hx, hn]; rfl
 have q1:∑ A∈(S.erase x).powersetCard p, ∑ y∈(S.erase x) \ A, f (insert x A)^2 = r * G1:=by
  rw [mul_sum]
  refine sum_congr rfl fun A hA => ?_
  obtain ⟨h1, h2⟩:=mem_powersetCard.mp hA
  rw [sum_const, nsmul_eq_mul, Finset.card_sdiff_of_subset h1, h2, hcard, Nat.cast_sub (by omega)]
  simp only [r, k]; push_cast; ring
 have q2:∑ A∈(S.erase x).powersetCard p, ∑ y∈(S.erase x) \ A, f (insert y A)^2 = k * G0:=by
  rw [R2 (S.erase x) p fun y A => f (insert y A)^2, <-R1 (S.erase x) p fun _ A => f A^2, mul_sum]
  refine sum_congr rfl fun A hA => ?_
  rw [sum_const, nsmul_eq_mul, (mem_powersetCard.mp hA).2]; push_cast; rfl
 have q3:(r*G1 - k*G0)^2<=D * (2*(r*G1 + k*G0)):=by
  rw [<-q1, <-q2, <-sum_sub_distrib, <-sum_add_distrib]
  simp only [<-sum_sub_distrib, <-sum_add_distrib]
  rw [hD]; unfold Dx
  rw [Finset.sum_sigma', Finset.sum_sigma', Finset.sum_sigma']
  have h1:=Finset.sum_mul_sq_le_sq_mul_sq
   (((S.erase x).powersetCard p).sigma fun A => (S.erase x) \ A)
   (fun q => f (insert x q.1) - f (insert q.2 q.1)) (fun q => f (insert x q.1) + f (insert q.2 q.1))
  have h2:∑ q∈((S.erase x).powersetCard p).sigma fun A => (S.erase x) \ A,
    (f (insert x q.1) - f (insert q.2 q.1)) * (f (insert x q.1) + f (insert q.2 q.1)) =
    ∑ q∈((S.erase x).powersetCard p).sigma fun A => (S.erase x) \ A, (f (insert x q.1)^2 - f (insert q.2 q.1)^2):=
   sum_congr rfl fun _ _ => by ring
  rw [h2] at h1
  refine h1.trans (mul_le_mul_of_nonneg_left ?_ (sum_nonneg fun _ _ => sq_nonneg _))
  rw [mul_sum]
  exact sum_le_sum fun q _ => by nlinarith [sq_nonneg (f (insert x q.1) - f (insert q.2 q.1))]
 have hc:0<=2 * (1/k + 1/r) * D:=by positivity
 suffices h:G1 * log G1 + G0 * log G0 - (G0+G1) * log (G0+G1) - G1 * log N1 - G0 * log N0 +
  (G0+G1) * log (N1+N0)<=2 * (1/k + 1/r) * D by linarith
 rcases (by positivity:(0:ℝ)<=G0+G1).eq_or_lt with h | hG
 . have h1:G0 = 0:=by linarith
   have h2:G1 = 0:=by linarith
   rw [h1, h2]; simpa using hc
 have t:∀ g N:ℝ, 0<=g->0 < N->g * log g - g * log N - g * log (G0+G1) + g * log (N1+N0) <=
   g * (g * (N1+N0)/(N*(G0+G1)) - 1):=by
  intro g N hg hN
  rcases hg.eq_or_lt with rfl | hg
  . simp
  have:=log_le_sub_one_of_pos (show 0 < g * (N1+N0)/(N*(G0+G1)) by positivity)
  rw [log_div (by positivity) (by positivity), log_mul (by positivity) (by positivity),
   log_mul (by positivity) (by positivity)] at this
  have:=mul_le_mul_of_nonneg_left this hg.le
  linarith
 have t1:=t G1 N1 hG1 hN1
 have t0:=t G0 N0 hG0 hN0
 have e:G1 * (G1 * (N1+N0)/(N1*(G0+G1)) - 1) + G0 * (G0 * (N1+N0)/(N0*(G0+G1)) - 1) =
   (r*G1 - k*G0)^2/(r*k*(G0+G1)):=by
  have hN0':N0 = N1*r/k:=by field_simp; linarith
  rw [hN0']; field_simp; ring
 have h5:(r*G1 - k*G0)^2/(r*k*(G0+G1))<=2 * (1/k + 1/r) * D:=by
  rw [div_le_iff₀ (by positivity)]
  have:2 * (1/k + 1/r) * D * (r*k*(G0+G1)) = D * (2*((r+k)*(G0+G1))):=by field_simp
  rw [this]
  refine q3.trans (mul_le_mul_of_nonneg_left ?_ hD0)
  nlinarith [mul_nonneg hk.le hG1, mul_nonneg hr.le hG0]
 linarith
theorem lsi (n:ℕ):∀ (S:Finset α), S.card = n->∀ (p:ℕ) (f:Finset α->ℝ),
  ent (S.powersetCard p) (fun A => f A^2)<=2 * (1/(p:ℝ) + 1/((n:ℝ)-p)) * Dsl S p f:=by
 induction n with
 | zero =>
  intro S hS p f
  rw [card_eq_zero.mp hS]
  rcases p with _ | p
  . simp [ent, Dsl]
  . simp [ent, Dsl, Finset.powersetCard_eq_empty.mpr (show (∅:Finset α).card < p+1 by simp)]
 | succ n ih =>
  intro S hS p f
  rcases p with _ | p
  . simp [ent, Dsl]
  rcases lt_trichotomy (p+1) (n+1) with hp | hp | hp
  . have h1:∀ x∈S, ent (S.powersetCard (p+1)) (fun A => f A^2) <=
      2 * (1/((p:ℝ)+1) + 1/((n:ℝ)-(p+1))) * Dsl (S.erase x) (p+1) f +
      2 * (1/(p:ℝ) + 1/((n:ℝ)-p)) * Dsl (S.erase x) p (fun A => f (insert x A)) +
      2 * (1/((p:ℝ)+1) + 1/((S.card:ℝ)-(p+1))) * Dx S p f x:=by
     intro x hx
     have hc:(S.erase x).card = n:=by rw [card_erase_of_mem hx, hS]; rfl
     have a1:=ih _ hc (p+1) f
     have a2:=ih _ hc p (fun A => f (insert x A))
     have a3:=two_pt S p f hx (by omega)
     push_cast at a1
     linarith
    have h2:=sum_le_sum h1
    rw [sum_const, nsmul_eq_mul, sum_add_distrib, sum_add_distrib, <-mul_sum,
     <-mul_sum, <-mul_sum, sum_Dx, sum_D0 S (p+1) f (by omega), sum_D1, hS] at h2
    have hD:=Dsl_nonneg S (p+1) f
    set D:=Dsl S (p+1) f
    push_cast at h2 ⊢
    have hk:(0:ℝ) < (p:ℝ)+1:=by positivity
    have hr:(0:ℝ) < (n:ℝ)-p:=by
     have:((p+1:ℕ):ℝ) < ((n+1:ℕ):ℝ):=by exact_mod_cast hp
     push_cast at this; linarith
    have hn:(0:ℝ) < (n:ℝ)+1:=by positivity
    have b1:(1/((p:ℝ)+1) + 1/((n:ℝ)-(p+1))) * ((n:ℝ)+1-(p+1)-1)<=((n:ℝ)-p-1)/(p+1) + 1:=by
     have:((n:ℝ)-(p+1))/((n:ℝ)-(p+1))<=1:=div_self_le_one _
     have e:(1/((p:ℝ)+1) + 1/((n:ℝ)-(p+1))) * ((n:ℝ)+1-(p+1)-1) =
      ((n:ℝ)-p-1)/(p+1) + ((n:ℝ)-(p+1))/((n:ℝ)-(p+1)):=by ring
     rw [e]; linarith
    have b2:(1/(p:ℝ) + 1/((n:ℝ)-p)) * p<=1 + p/((n:ℝ)-p):=by
     have:(p:ℝ)/p<=1:=div_self_le_one _
     have e:(1/(p:ℝ) + 1/((n:ℝ)-p)) * p = (p:ℝ)/p + p/((n:ℝ)-p):=by ring
     rw [e]; linarith
    have b3:((n:ℝ)-p-1)/(p+1) + 1 + (1 + p/((n:ℝ)-p)) + (1/((p:ℝ)+1) + 1/((n:ℝ)+1-(p+1))) =
      ((n:ℝ)+1) * (1/((p:ℝ)+1) + 1/((n:ℝ)+1-(p+1))):=by
     have:(n:ℝ)+1-(p+1) = n-p:=by ring
     rw [this]; field_simp; ring
    have b4:=mul_le_mul_of_nonneg_right b1 hD
    have b5:=mul_le_mul_of_nonneg_right b2 hD
    have b6:((n:ℝ)+1) * ent (S.powersetCard (p+1)) (fun A => f A^2) <=
      ((n:ℝ)+1) * (2 * (1/((p:ℝ)+1) + 1/((n:ℝ)+1-(p+1))) * D):=by
     have:=congrArg (. * D) b3
     nlinarith
    exact le_of_mul_le_mul_left b6 hn
  . have:S.powersetCard (p+1) = {S}:=by rw [hp, <-hS, Finset.powersetCard_self]
    simp [ent, Dsl, this]
  . have:S.powersetCard (p+1) = ∅:=Finset.powersetCard_eq_empty.mpr (by omega)
    simp [ent, Dsl, this]
lemma choose_small {ε:ℝ} (h0:0 < ε) (h1:ε<=1) (n p:ℕ) (hpn:p<=n) (hp:(p:ℝ)<=(ε/3)^2 * n) :
  log (n.choose p)<=ε * n:=by
 obtain ⟨θ, hθ⟩:∃ θ, θ = (ε/3)^2:=⟨_, rfl⟩
 rw [<-hθ] at hp
 have ht:0 < θ:=by rw [hθ]; positivity
 have h2:(n.choose p:ℝ) * θ^p<=(1+θ)^n:=by
  rw [add_comm, add_pow]
  refine le_trans (le_of_eq ?_) (single_le_sum (f:=fun m => θ^m * 1^(n-m) * (n.choose m:ℝ))
   (fun _ _ => by positivity) (mem_range.mpr (Nat.lt_succ_of_le hpn)))
  simp [mul_comm]
 have hC:(0:ℝ) < n.choose p:=by exact_mod_cast Nat.choose_pos hpn
 have h3:=log_le_log (by positivity) h2
 rw [log_mul hC.ne' (by positivity), log_pow, log_pow] at h3
 have h4:log (1+θ)<=θ:=by linarith [log_le_sub_one_of_pos (show 0 < 1+θ by positivity)]
 have h5:-log θ<=2 * (3/ε - 1):=by
  have:=log_le_sub_one_of_pos (show 0 < 3/ε by positivity)
  have e:log θ = -(2 * log (3/ε)):=by
   rw [hθ, log_pow, log_div h0.ne' (by norm_num), log_div (by norm_num) h0.ne']; push_cast; ring
  rw [e]; linarith
 have hn:(0:ℝ)<=n:=Nat.cast_nonneg _
 have h6:(p:ℝ) * -log θ<=θ * n * (2*(3/ε)):=by
  have:(0:ℝ)<=2 * (3/ε - 1):=by
   have:1<=3/ε:=by rw [le_div_iff₀ h0]; linarith
   linarith
  calc (p:ℝ) * -log θ<=p * (2 * (3/ε - 1)):=mul_le_mul_of_nonneg_left h5 (Nat.cast_nonneg _)
   _<=θ * n * (2 * (3/ε - 1)):=mul_le_mul_of_nonneg_right hp this
   _<=_:=mul_le_mul_of_nonneg_left (by linarith) (by positivity)
 have h7:θ * n * (2*(3/ε)) = 2/3 * ε * n:=by rw [hθ]; field_simp
 have h8:(n:ℝ) * log (1+θ)<=n * θ:=mul_le_mul_of_nonneg_left h4 hn
 have h9:θ<=ε/9:=by rw [hθ]; nlinarith
 nlinarith
lemma weak_lsi {ε:ℝ} (h0:0 < ε) (h1:ε<=1) (S:Finset α) (p:ℕ) (f:Finset α->ℝ) :
  ent (S.powersetCard p) (fun A => f A^2)<=ε * S.card * ∑ A∈S.powersetCard p, f A^2 +
   (36/ε^2)/S.card * Dsl S p f:=by
 have hG:0<=∑ A∈S.powersetCard p, f A^2:=sum_nonneg fun _ _ => sq_nonneg _
 have hD:=Dsl_nonneg S p f
 by_cases hp:p<=S.card
 swap
 . have:S.powersetCard p = ∅:=Finset.powersetCard_eq_empty.mpr (by omega)
   simp [ent, Dsl, this]
 have hK:0<=(36/ε^2)/S.card * Dsl S p f:=by positivity
 have hE:0<=ε * S.card * ∑ A∈S.powersetCard p, f A^2:=by positivity
 by_cases h2:(p:ℝ)<=(ε/3)^2 * S.card
 . have h3:=ent_triv (S.powersetCard p) (fun A => f A^2) fun _ => sq_nonneg _
   rw [card_powersetCard] at h3
   have:=mul_le_mul_of_nonneg_left (choose_small h0 h1 _ _ hp h2) hG
   linarith
 by_cases h3:((S.card - p:ℕ):ℝ)<=(ε/3)^2 * S.card
 . have h4:=ent_triv (S.powersetCard p) (fun A => f A^2) fun _ => sq_nonneg _
   rw [card_powersetCard, <-Nat.choose_symm hp] at h4
   have:=mul_le_mul_of_nonneg_left (choose_small h0 h1 _ _ (Nat.sub_le _ _) h3) hG
   linarith
 push Not at h2 h3
 refine (lsi S.card S rfl p f).trans ?_
 have hn:(0:ℝ) < S.card:=by
  by_contra h
  have:(S.card:ℝ) = 0:=le_antisymm (not_lt.mp h) (Nat.cast_nonneg _)
  have h4:S.card = 0:=by exact_mod_cast this
  have:p = 0:=by omega
  rw [this, h4] at h2; simp at h2
 rw [Nat.cast_sub hp] at h3
 have hθ:0 < (ε/3)^2 * S.card:=by positivity
 have a1:1/(p:ℝ)<=1/((ε/3)^2 * S.card):=one_div_le_one_div_of_le hθ h2.le
 have a2:1/((S.card:ℝ)-p)<=1/((ε/3)^2 * S.card):=one_div_le_one_div_of_le hθ h3.le
 have a3:2 * (1/(p:ℝ) + 1/((S.card:ℝ)-p))<=(36/ε^2)/S.card:=by
  have:(36/ε^2)/S.card = 4 * (1/((ε/3)^2 * S.card)):=by field_simp; norm_num
  rw [this]; linarith
 have:=mul_le_mul_of_nonneg_right a3 hD
 linarith
end slice
section blocks
variable {α ι:Type} [DecidableEq α] [DecidableEq ι]
def cls (B:ι->Finset α) (J:Finset ι) (a:ι->ℕ):Finset (Finset α):=
 (J.biUnion B).powerset.filter fun A => ∀ b∈J, (A ∩ B b).card = a b
noncomputable def Db (B:ι->Finset α) (𝒞:Finset (Finset α)) (f:Finset α->ℝ) (b:ι):ℝ:=
 ∑ A∈𝒞, ∑ x∈A ∩ B b, ∑ y∈B b \ A, (f A - f (insert y (A.erase x)))^2
lemma sum_cls (B:ι->Finset α) (hB:∀ b c, b ≠ c->Disjoint (B b) (B c)) (J:Finset ι) (b:ι) (hb:b ∉ J)
  (a:ι->ℕ) (F:Finset α->ℝ) :
  ∑ A∈cls B (insert b J) a, F A = ∑ q∈cls B J a ×ˢ (B b).powersetCard (a b), F (q.1 ∪ q.2):=by
 have dJ:∀ A ⊆ J.biUnion B, Disjoint A (B b):=by
  intro A hA
  refine Finset.disjoint_of_subset_left hA ?_
  rw [Finset.disjoint_biUnion_left]
  exact fun c hc => hB c b fun h => hb (h ▸ hc)
 symm
 refine Finset.sum_bij' (fun q _ => q.1 ∪ q.2) (fun A _ => (A \ B b, A ∩ B b)) ?_ ?_ ?_ ?_ ?_
 . rintro ⟨A1, A2⟩ h
   simp only [mem_product, cls, mem_filter, mem_powerset, mem_powersetCard] at h ⊢
   obtain ⟨⟨h1, h2⟩, h3, h4⟩:=h
   have d1:=dJ A1 h1
   refine ⟨?_, ?_⟩
   . rw [Finset.biUnion_insert, Finset.union_comm]; exact Finset.union_subset_union h3 h1
   . intro c hc
     rcases mem_insert.mp hc with rfl | hc
     . rw [Finset.union_inter_distrib_right, Finset.disjoint_iff_inter_eq_empty.mp d1, empty_union,
        Finset.inter_eq_left.mpr h3, h4]
     . have:A2 ∩ B c = ∅:=by
        rw [<-Finset.disjoint_iff_inter_eq_empty]
        exact Finset.disjoint_of_subset_left h3 (hB b c fun h => hb (h ▸ hc))
       rw [Finset.union_inter_distrib_right, this, union_empty, h2 c hc]
 . intro A h
   simp only [mem_product, cls, mem_filter, mem_powerset, mem_powersetCard] at h ⊢
   obtain ⟨h1, h2⟩:=h
   refine ⟨⟨?_, ?_⟩, inter_subset_right, h2 b (mem_insert_self _ _)⟩
   . intro x hx
     obtain ⟨hx1, hx2⟩:=mem_sdiff.mp hx
     have:=h1 hx1
     rw [Finset.biUnion_insert, mem_union] at this
     exact this.resolve_left hx2
   . intro c hc
     rw [<-h2 c (Finset.mem_insert_of_mem hc)]
     congr 1
     ext x
     simp only [mem_inter, mem_sdiff]
     constructor
     . rintro ⟨⟨h3, _⟩, h5⟩; exact ⟨h3, h5⟩
     . rintro ⟨h3, h5⟩
       exact ⟨⟨h3, fun h6 => disjoint_left.mp (hB b c fun h => hb (h ▸ hc)) h6 h5⟩, h5⟩
 . rintro ⟨A1, A2⟩ h
   simp only [mem_product, cls, mem_filter, mem_powerset, mem_powersetCard] at h
   obtain ⟨⟨h1, h2⟩, h3, h4⟩:=h
   have d1:=dJ A1 h1
   refine Prod.ext ?_ ?_
   . change (A1 ∪ A2) \ B b = A1
     rw [Finset.union_sdiff_distrib, Finset.sdiff_eq_self_of_disjoint d1, Finset.sdiff_eq_empty_iff_subset.mpr h3,
      union_empty]
   . change (A1 ∪ A2) ∩ B b = A2
     rw [Finset.union_inter_distrib_right, Finset.disjoint_iff_inter_eq_empty.mp d1, empty_union,
      Finset.inter_eq_left.mpr h3]
 . intro A _; exact Finset.sdiff_union_inter _ _
 . intro _ _; rfl
lemma card_cls (B:ι->Finset α) (hB:∀ b c, b ≠ c->Disjoint (B b) (B c)) (J:Finset ι) (a:ι->ℕ) :
  ((cls B J a).card:ℝ) = ∏ b∈J, ((B b).card.choose (a b):ℝ):=by
 induction J using induction_on with
 | empty => simp [cls]
 | insert b J hb ih =>
  have:=sum_cls B hB J b hb a fun _ => 1
  rw [sum_const, sum_const, nsmul_eq_mul, nsmul_eq_mul, mul_one, mul_one, card_product,
   card_powersetCard] at this
  rw [this, prod_insert hb, Nat.cast_mul, ih, mul_comm]
theorem block_ent {ε:ℝ} (h0:0 < ε) (h1:ε<=1) (B:ι->Finset α) (hB:∀ b c, b ≠ c->Disjoint (B b) (B c))
  (J:Finset ι) (a:ι->ℕ):∀ f:Finset α->ℝ,
  ent (cls B J a) (fun A => f A^2)<=∑ b∈J, (ε * (B b).card * ∑ A∈cls B J a, f A^2 +
   (36/ε^2)/(B b).card * Db B (cls B J a) f b):=by
 induction J using induction_on with
 | empty => intro f; simp [cls, ent]
 | insert b J hb ih =>
  intro f
  have dJ:∀ A∈cls B J a, ∀ z∈A, z ∉ B b:=by
   intro A hA z hz hz'
   have:=(mem_powerset.mp (mem_filter.mp hA).1) hz
   obtain ⟨c, hc, hzc⟩:=Finset.mem_biUnion.mp this
   exact disjoint_left.mp (hB c b fun h => hb (h ▸ hc)) hzc hz'
  have e0:ent (cls B (insert b J) a) (fun A => f A^2) =
    ent (cls B J a ×ˢ (B b).powersetCard (a b)) (fun q => f (q.1 ∪ q.2)^2):=by
   unfold ent
   rw [sum_cls B hB J b hb a, sum_cls B hB J b hb a]
   have hc:=card_cls B hB (insert b J) a
   rw [prod_insert hb, <-card_cls B hB J a] at hc
   rw [hc, card_product, card_powersetCard, Nat.cast_mul, mul_comm (((B b).card.choose (a b):ℕ):ℝ)]
  rw [e0]
  refine (ent_prod _ _ (fun A1 A2 => f (A1 ∪ A2)^2) fun _ _ => sq_nonneg _).trans ?_
  rw [Finset.sum_insert hb]
  refine add_le_add ?_ ?_
  . refine (sum_le_sum fun A1 _ => weak_lsi h0 h1 (B b) (a b) fun A2 => f (A1 ∪ A2)).trans (le_of_eq ?_)
    rw [sum_add_distrib, <-mul_sum, <-mul_sum, sum_cls B hB J b hb a, sum_product]
    congr 2
    unfold Db Dsl
    rw [sum_cls B hB J b hb a, sum_product]
    refine sum_congr rfl fun A1 hA1 => sum_congr rfl fun A2 hA2 => ?_
    have h3:=(mem_powersetCard.mp hA2).1
    have e1:(A1 ∪ A2) ∩ B b = A2:=by
     ext z; simp only [mem_inter, mem_union]
     exact ⟨fun h => h.1.resolve_left fun h' => dJ A1 hA1 z h' h.2, fun h => ⟨Or.inr h, h3 h⟩⟩
    have e2:B b \ (A1 ∪ A2) = B b \ A2:=by
     ext z; simp only [mem_sdiff, mem_union]
     exact ⟨fun h => ⟨h.1, fun h' => h.2 (Or.inr h')⟩,
      fun h => ⟨h.1, fun h' => h'.elim (fun h' => dJ A1 hA1 z h' h.1) h.2⟩⟩
    rw [e1, e2]
    refine sum_congr rfl fun x hx => sum_congr rfl fun y _ => ?_
    have:A1 ∪ insert y (A2.erase x) = insert y ((A1 ∪ A2).erase x):=by
     ext z
     have hxA:x ∉ A1:=fun h => dJ A1 hA1 x h (h3 hx)
     simp only [mem_insert, mem_union, mem_erase]
     constructor
     . rintro (h | h | h)
       . exact Or.inr ⟨fun h' => hxA (h' ▸ h), Or.inl h⟩
       . exact Or.inl h
       . exact Or.inr ⟨h.1, Or.inr h.2⟩
     . rintro (h | ⟨h, h' | h'⟩)
       . exact Or.inr (Or.inl h)
       . exact Or.inl h'
       . exact Or.inr (Or.inr ⟨h, h'⟩)
    beta_reduce
    rw [this]
  . refine (sum_le_sum fun A2 _ => ih fun A1 => f (A1 ∪ A2)).trans (le_of_eq ?_)
    rw [sum_comm]
    refine sum_congr rfl fun c hc => ?_
    rw [sum_add_distrib, <-mul_sum, <-mul_sum, sum_cls B hB J b hb a, Finset.sum_product_right]
    congr 2
    unfold Db
    rw [sum_cls B hB J b hb a, Finset.sum_product_right]
    refine sum_congr rfl fun A2 hA2 => sum_congr rfl fun A1 hA1 => ?_
    have h3:=(mem_powersetCard.mp hA2).1
    have dc:∀ z∈A2, z ∉ B c:=fun z hz => disjoint_left.mp (hB b c fun h => hb (h ▸ hc)) (h3 hz)
    have e1:(A1 ∪ A2) ∩ B c = A1 ∩ B c:=by
     ext z; simp only [mem_inter, mem_union]
     exact ⟨fun h => ⟨h.1.resolve_right fun h' => dc z h' h.2, h.2⟩, fun h => ⟨Or.inl h.1, h.2⟩⟩
    have e2:B c \ (A1 ∪ A2) = B c \ A1:=by
     ext z; simp only [mem_sdiff, mem_union]
     exact ⟨fun h => ⟨h.1, fun h' => h.2 (Or.inl h')⟩, fun h => ⟨h.1, fun h' => h'.elim h.2 fun h' => dc z h' h.1⟩⟩
    rw [e1, e2]
    refine sum_congr rfl fun x hx => sum_congr rfl fun y _ => ?_
    have:insert y (A1.erase x) ∪ A2 = insert y ((A1 ∪ A2).erase x):=by
     ext z
     have hxA:x ∉ A2:=fun h => dc x h (mem_inter.mp hx).2
     simp only [mem_insert, mem_union, mem_erase]
     constructor
     . rintro ((h | h) | h)
       . exact Or.inl h
       . exact Or.inr ⟨h.1, Or.inl h.2⟩
       . exact Or.inr ⟨fun h' => hxA (h' ▸ h), Or.inr h⟩
     . rintro (h | ⟨h, h' | h'⟩)
       . exact Or.inl (Or.inl h)
       . exact Or.inl (Or.inr ⟨h, h'⟩)
       . exact Or.inr h'
    beta_reduce
    rw [this]
end blocks
end FME
end
section
namespace FME
open Finset (sum_mul sum_le_sum single_le_sum sum_nonneg sum_comm sum_eq_zero_iff_of_nonneg sum_eq_zero sum_sub_distrib sum_div mul_sum sum_congr sum_add_distrib sum_product card_product mem_sigma mem_powersetCard card_erase_of_mem notMem_erase mem_insert_self insert_erase erase_insert mem_sdiff sum_image disjoint_left mem_image sum_const mem_erase mem_insert card_powersetCard card_eq_zero mem_range mem_product mem_filter mem_powerset empty_union union_empty inter_subset_right mem_union mem_inter induction_on prod_insert mem_univ card_univ prod_const mem_Icc subset_univ sum_le_sum_of_subset_of_nonneg sum_neg_distrib sum_pos card_range mem_coe card_le_card prod_congr prod_nonneg prod_le_prod₀ prod_mul_distrib card_le_univ)
open Real (log log_le_sub_one_of_pos log_div log_le_log log_mul log_pow exp exp_zero exp_pos rpow_pos_of_pos mul_rpow rpow_natCast rpow_mul log_rpow norm_eq_abs dist_eq)
open Matrix FDD
section rep
variable {X I Ω:Type} [Fintype X] [DecidableEq X] [Fintype I] [Fintype Ω] [DecidableEq Ω]
noncomputable def TA (act:Equiv.Perm X->Ω->Ω) (σ:Equiv.Perm X):Matrix Ω Ω ℝ:=
 Matrix.of fun y z => if act σ y = z then 1 else 0
lemma TA_net (act:Equiv.Perm X->Ω->Ω) (h1:∀ w, act 1 w = w) (hm:∀ σ ρ w, act (ρ * σ) w = act ρ (act σ w))
  (τ:I->Equiv.Perm X) (n:ℕ):∑ q:Fin n->I, TA act (FSM.net τ q) = (∑ i, TA act (τ i))^n:=by
 have hmul:∀ σ ρ:Equiv.Perm X, TA act σ * TA act ρ = TA act (ρ * σ):=by
  intro σ ρ; ext a b
  simp only [TA, Matrix.mul_apply, Matrix.of_apply, ite_mul, one_mul, zero_mul, Finset.sum_ite_eq, mem_univ,
   ite_true, hm]
 induction n with
 | zero =>
  ext a b
  simp only [FSM.net, TA, List.finRange_zero, List.foldl_nil, Fintype.sum_unique, pow_zero, Matrix.one_apply,
   Matrix.of_apply, h1]
 | succ n ih =>
  rw [<-(Fin.snocEquiv (fun _:Fin (n+1) => I)).sum_comp, Fintype.sum_prod_type, sum_comm]
  simp only [FSM.snoc, <-hmul, <-mul_sum]
  rw [<-sum_mul, ih, pow_succ]
lemma act_rep (act:Equiv.Perm X->Ω->Ω) (h1:∀ w, act 1 w = w) (hm:∀ σ ρ w, act (ρ * σ) w = act ρ (act σ w))
  (τ:I->Equiv.Perm X) (t:ℝ) (y z:Ω) :
  hk (gen fun i w => act (τ i) w) t y z = exp (-(Fintype.card I:ℝ)*t/2) *
   FSM.totf τ (t/2) (fun σ => if act σ y = z then 1 else 0):=by
 have e0:(gen fun i w => act (τ i) w) =
   ((Fintype.card I:ℝ)/2) • (1:Matrix Ω Ω ℝ) - (1/2:ℝ) • ∑ i, TA act (τ i):=by
  ext y z
  rw [Matrix.sub_apply, Matrix.smul_apply, Matrix.smul_apply, Matrix.sum_apply]
  simp only [gen, TA, Matrix.of_apply, sum_sub_distrib, Matrix.one_apply, smul_eq_mul, sum_const,
   nsmul_eq_mul, card_univ]
  ring
 have e:hk (gen fun i w => act (τ i) w) t =
   exp (-(Fintype.card I:ℝ)*t/2) • hk (∑ i, TA act (τ i)) (-(t/2)):=by
  unfold hk
  have:(-t) • (gen fun i w => act (τ i) w) = (-(Fintype.card I:ℝ)*t/2) • (1:Matrix Ω Ω ℝ) +
    (-(-(t/2))) • ∑ i, TA act (τ i):=by
   rw [e0]; module
  rw [this, Matrix.exp_add_of_commute _ _ ((Commute.one_left _).smul_left _)]
  have h2:NormedSpace.exp ((-(Fintype.card I:ℝ)*t/2) • (1:Matrix Ω Ω ℝ)) =
    exp (-(Fintype.card I:ℝ)*t/2) • (1:Matrix Ω Ω ℝ):=by
   rw [<-Matrix.diagonal_one, <-Matrix.diagonal_smul, Matrix.exp_diagonal, <-Matrix.diagonal_smul]
   congr 1; funext i; simp [Pi.coe_exp, Real.exp_eq_exp_ℝ]
  rw [h2, smul_mul_assoc, one_mul]
 rw [e, Matrix.smul_apply, smul_eq_mul]
 congr 1
 rw [<-(hk_hasSum (∑ i, TA act (τ i)) (-(t/2)) y z).tsum_eq]
 unfold FSM.totf
 refine tsum_congr fun n => ?_
 rw [neg_neg, smul_pow, <-TA_net act h1 hm, Matrix.smul_apply, Matrix.sum_apply, smul_eq_mul]
 simp only [TA, Matrix.of_apply]
 ring
lemma act_avg (act:Equiv.Perm X->Ω->Ω) (h1:∀ w, act 1 w = w) (hm:∀ σ ρ w, act (ρ * σ) w = act ρ (act σ w))
  (τ:I->Equiv.Perm X) (t:ℝ) (y:Ω) (F:Ω->ℝ) :
  ∑ z, hk (gen fun i w => act (τ i) w) t y z * F z = exp (-(Fintype.card I:ℝ)*t/2) *
   FSM.totf τ (t/2) (fun σ => F (act σ y)):=by
 have:(fun σ => F (act σ y)) = fun σ => ∑ z, F z * (if act σ y = z then (1:ℝ) else 0):=by
  funext σ; simp
 rw [this, FSM.tot_sum, mul_sum]
 refine sum_congr rfl fun z _ => ?_
 rw [act_rep act h1 hm, FSM.tot_mul]; ring
end rep
section chain
variable {X I:Type} [Fintype X] [DecidableEq X] [Fintype I]
noncomputable def GF (τ:I->Equiv.Perm X):Matrix (Finset X) (Finset X) ℝ:=gen fun i A => A.image (τ i)
lemma im_mul (σ ρ:Equiv.Perm X) (A:Finset X):A.image (ρ * σ) = (A.image σ).image ρ:=by
 rw [Finset.image_image]; rfl
lemma PF_rep (τ:I->Equiv.Perm X) (t:ℝ) (A B:Finset X) :
  hk (GF τ) t A B = exp (-(Fintype.card I:ℝ)*t/2) *
   FSM.totf τ (t/2) (fun σ => if A.image σ = B then 1 else 0):=
 act_rep (fun σ (A:Finset X) => A.image σ) (fun A => by simp) (fun σ ρ A => im_mul σ ρ A) τ t A B
lemma PF_avg (τ:I->Equiv.Perm X) (t:ℝ) (A:Finset X) (F:Finset X->ℝ) :
  ∑ C, hk (GF τ) t A C * F C = exp (-(Fintype.card I:ℝ)*t/2) *
   FSM.totf τ (t/2) (fun σ => F (A.image σ)):=
 act_avg (fun σ (A:Finset X) => A.image σ) (fun A => by simp) (fun σ ρ A => im_mul σ ρ A) τ t A F
lemma PF_nonneg (τ:I->Equiv.Perm X) {t:ℝ} (ht:0<=t) (A B:Finset X):0<=hk (GF τ) t A B:=
 hk_nonneg _ (gen_off _) ht _ _
lemma PF_row (τ:I->Equiv.Perm X) (t:ℝ) (A:Finset X):∑ C, hk (GF τ) t A C = 1:=
 hk_row _ (gen_row _) t A
lemma PF_card (τ:I->Equiv.Perm X) (t:ℝ) (A C:Finset X) (h:C.card ≠ A.card):hk (GF τ) t A C = 0:=by
 refine hk_block (GF τ) (fun D => D.card = A.card) ?_ t A C rfl h
 intro D E hD hE
 unfold GF gen
 have h1:D ≠ E:=by rintro rfl; exact hE hD
 have h2:∀ i, D.image (τ i) ≠ E:=by
  rintro i rfl; exact hE (by rw [Finset.card_image_of_injective _ (τ i).injective, hD])
 simp [h1, h2]
variable (τ:I->Equiv.Perm X) (hτ:∀ i, ∃ a b, τ i = Equiv.swap a b)
include hτ in
lemma im_inv (i:I):Function.Involutive (fun A:Finset X => A.image (τ i)):=by
 obtain ⟨a, b, h⟩:=hτ i
 intro A
 beta_reduce
 rw [<-im_mul, h]; simp
include hτ in
lemma GF_tr:(GF τ)ᵀ = GF τ:=gen_transpose _ (im_inv τ hτ)
include hτ in
lemma PF_symm (t:ℝ) (A B:Finset X):hk (GF τ) t A B = hk (GF τ) t B A:=hk_symm _ (GF_tr τ hτ) t A B
include hτ in
lemma PF_compl (t:ℝ) (A C:Finset X):hk (GF τ) t Aᶜ Cᶜ = hk (GF τ) t A C:=by
 let ρ:Finset X ≃ Finset X:=⟨fun A => Aᶜ, fun A => Aᶜ, fun A => compl_compl A, fun A => compl_compl A⟩
 refine hk_equiv (GF τ) ρ ?_ t A C
 intro D E
 have h1:(ρ D = ρ E) = (D = E):=propext ρ.injective.eq_iff
 have h2:∀ i, ((ρ D).image (τ i) = ρ E) = (D.image (τ i) = E):=by
  intro i
  have:(ρ D).image (τ i) = ρ (D.image (τ i)):=by
   ext x
   change x∈Dᶜ.image (τ i) ↔ x∈(D.image (τ i))ᶜ
   simp only [mem_image, Finset.mem_compl]
   constructor
   . rintro ⟨a, ha, rfl⟩ ⟨b, hb, h⟩
     exact ha ((τ i).injective h ▸ hb)
   . intro h
     exact ⟨(τ i).symm x, fun h' => h ⟨_, h', by simp⟩, by simp⟩
  rw [this]; exact propext ρ.injective.eq_iff
 simp only [GF, gen, h1, h2]
include hτ in
lemma lig {t:ℝ} (ht:0<=t) (φ:X->ℝ) (hφ:∀ x, 0<=φ x) (A:Finset X) :
  ∑ C, hk (GF τ) t A C * ∏ x∈C, φ x<=∏ x∈A, ∑ y, hk (G1 τ) t x y * φ y:=by
 let y:Fin A.card->X:=fun k => (A.equivFin.symm k:X)
 have hy:Function.Injective y:=fun a b h => A.equivFin.symm.injective (Subtype.ext h)
 have pr:∀ g:X->ℝ, ∏ x∈A, g x = ∏ k, g (y k):=by
  intro g
  rw [<-Finset.prod_coe_sort A g]
  exact (Equiv.prod_comp A.equivFin.symm (fun a:A => g a)).symm
 have h:=liggett τ hτ ht φ hφ y hy
 rw [pr]
 refine le_trans (le_of_eq ?_) h
 rw [PF_avg]
 have h2:=act_avg (fun σ (w:Fin A.card->X) => fun k => σ (w k)) (fun w => rfl) (fun σ ρ w => rfl) τ t y
  (fun w => ∏ k, φ (w k))
 refine Eq.trans ?_ h2.symm
 congr 2
 funext σ
 rw [Finset.prod_image fun a _ b _ h => σ.injective h, pr]
end chain
section energy
variable {n:Type} [Fintype n] [DecidableEq n]
lemma energy_log (A:Matrix n n ℝ) (hA:Aᵀ = A) (hp:∀ x:n->ℝ, 0<=x ⬝ᵥ (A *ᵥ x)) {t:ℝ}
  (x:n->ℝ) (hx:x ⬝ᵥ x = 1) (hf:0 < (hk A t *ᵥ x) ⬝ᵥ (hk A t *ᵥ x)) :
  2*t*((hk A t *ᵥ x) ⬝ᵥ (A *ᵥ (hk A t *ᵥ x))) <=
   -(((hk A t *ᵥ x) ⬝ᵥ (hk A t *ᵥ x)) * log ((hk A t *ᵥ x) ⬝ᵥ (hk A t *ᵥ x))):=by
 obtain ⟨U, lam, h1, h2, hl, h3, h4⟩:=spec A hA hp
 have e:(hk A t *ᵥ x) ⬝ᵥ (A *ᵥ (hk A t *ᵥ x)) = x ⬝ᵥ ((A * hk A (2*t)) *ᵥ x):=by
  have h5:A * hk A (2*t) = hk A t * (A * hk A t):=by
   rw [two_mul, hk_plus, <-mul_assoc, hk_comm, mul_assoc, hk_comm A t]
  rw [h5, mulVec_mulVec, <-mulVec_mulVec x (hk A t), dotProduct_mulVec x (hk A t), <-mulVec_transpose, hk_transpose A hA]
 have e1:(hk A t *ᵥ x) ⬝ᵥ (hk A t *ᵥ x) = x ⬝ᵥ (hk A (2*t) *ᵥ x):=by
  rw [two_mul, hk_plus, <-mulVec_mulVec, dotProduct_mulVec x, <-mulVec_transpose, hk_transpose A hA]
 have e2:x ⬝ᵥ x = x ⬝ᵥ (hk A 0 *ᵥ x):=by rw [hk_zero, one_mulVec]
 have e3:A * hk A (2*t) = U * diagonal (fun i => lam i * exp (-(2*t) * lam i)) * Uᵀ:=by
  rw [h4]; conv_lhs => rw [h3]
  rw [show U * diagonal lam * Uᵀ * (U * diagonal (fun i => exp (-(2*t) * lam i)) * Uᵀ) =
   U * (diagonal lam * (Uᵀ * U) * diagonal (fun i => exp (-(2*t) * lam i))) * Uᵀ by
   simp only [mul_assoc], h2, mul_one, diagonal_mul_diagonal]
 rw [e2, h4, quad_diag] at hx
 rw [e1] at hf
 rw [e, e1]
 have ef:x ⬝ᵥ (hk A (2*t) *ᵥ x) = ∑ i, exp (-(2*t) * lam i) * ((Uᵀ *ᵥ x) i)^2:=by rw [h4, quad_diag]
 rw [e3, quad_diag]
 set f:=x ⬝ᵥ (hk A (2*t) *ᵥ x)
 simp only [neg_zero, zero_mul, exp_zero, one_mul] at hx
 have key:∀ i, 2*t*(lam i * exp (-(2*t) * lam i) * ((Uᵀ *ᵥ x) i)^2) <=
   f * ((Uᵀ *ᵥ x) i)^2 - (1 + log f) * (exp (-(2*t) * lam i) * ((Uᵀ *ᵥ x) i)^2):=by
  intro i
  have h:=gibbs (exp_pos (-(2*t) * lam i)).le hf.le (fun h => absurd h hf.ne')
  rw [Real.log_exp] at h
  have:=mul_le_mul_of_nonneg_right h (sq_nonneg ((Uᵀ *ᵥ x) i))
  nlinarith
 have hs:=sum_le_sum fun i (_:i∈Finset.univ) => key i
 rw [<-mul_sum, sum_sub_distrib, <-mul_sum, <-mul_sum, hx, <-ef] at hs
 linarith
end energy
section psi
variable {X I:Type} [Fintype X] [DecidableEq X] [Fintype I]
variable (τ:I->Equiv.Perm X) (hτ:∀ i, ∃ a b, τ i = Equiv.swap a b)
include hτ in
lemma psi_sq (t:ℝ) (A:Finset X):∑ C, hk (GF τ) t A C^2 = hk (GF τ) (2*t) A A:=by
 rw [two_mul, hk_plus, Matrix.mul_apply]
 exact sum_congr rfl fun C _ => by rw [PF_symm τ hτ t C A, sq]
include hτ in
lemma psi_low (t:ℝ) (A:Finset X):(1/2:ℝ)^(Fintype.card X)<=hk (GF τ) (2*t) A A:=by
 rw [<-psi_sq τ hτ]
 have h:=Finset.sum_mul_sq_le_sq_mul_sq Finset.univ (fun C => hk (GF τ) t A C) (fun _ => (1:ℝ))
 simp only [mul_one, PF_row, one_pow, sum_const, card_univ, Fintype.card_finset, nsmul_eq_mul] at h
 rw [one_div, inv_pow, inv_le_iff_one_le_mul₀ (by positivity)]
 push_cast at h
 linarith
include hτ in
lemma psi_energy {t:ℝ} (ht:0 < t) (A:Finset X) :
  ∑ C, ∑ i, (hk (GF τ) t A C - hk (GF τ) t A (C.image (τ i)))^2 <=
   2 * Fintype.card X / t * hk (GF τ) (2*t) A A:=by
 let x:Finset X->ℝ:=Pi.single A 1
 have hx:∀ C, (hk (GF τ) t *ᵥ x) C = hk (GF τ) t A C:=by
  intro C
  simp only [x, mulVec_single_one, Matrix.col_apply]
  exact PF_symm τ hτ t C A
 have hlow:=psi_low τ hτ t A
 have hpos:0 < hk (GF τ) (2*t) A A:=lt_of_lt_of_le (by positivity) hlow
 have hf:(hk (GF τ) t *ᵥ x) ⬝ᵥ (hk (GF τ) t *ᵥ x) = hk (GF τ) (2*t) A A:=by
  rw [<-psi_sq τ hτ]; simp only [dotProduct, hx, sq]
 have h:=energy_log (GF τ) (GF_tr τ hτ) (gen_psd _ (im_inv τ hτ)) (t:=t) x (by simp [x]) (by rw [hf]; exact hpos)
 have hq:=gen_quad (fun i (A:Finset X) => A.image (τ i)) (im_inv τ hτ) (hk (GF τ) t *ᵥ x)
 rw [hf] at h
 change (hk (GF τ) t *ᵥ x) ⬝ᵥ (GF τ *ᵥ (hk (GF τ) t *ᵥ x)) = _ at hq
 rw [hq] at h
 simp only [hx] at h
 set Q:=∑ C, ∑ i, (hk (GF τ) t A C - hk (GF τ) t A (C.image (τ i)))^2
 set f:=hk (GF τ) (2*t) A A
 have hl:=log_le_log (by positivity) hlow
 rw [log_pow, one_div, Real.log_inv] at hl
 have hl2:log 2<=1:=by linarith [Real.log_two_lt_d9]
 have hc:(0:ℝ)<=Fintype.card X:=Nat.cast_nonneg _
 have h5:-log f<=Fintype.card X:=by nlinarith
 have h6:-(f * log f)<=f * Fintype.card X:=by nlinarith
 rw [div_mul_eq_mul_div, le_div_iff₀ ht]
 nlinarith
end psi
end FME
end
section
namespace FME
open Finset (sum_mul sum_le_sum single_le_sum sum_nonneg sum_comm sum_eq_zero_iff_of_nonneg sum_eq_zero sum_sub_distrib sum_div mul_sum sum_congr sum_add_distrib sum_product card_product mem_sigma mem_powersetCard card_erase_of_mem notMem_erase mem_insert_self insert_erase erase_insert mem_sdiff sum_image disjoint_left mem_image sum_const mem_erase mem_insert card_powersetCard card_eq_zero mem_range mem_product mem_filter mem_powerset empty_union union_empty inter_subset_right mem_union mem_inter induction_on prod_insert mem_univ card_univ prod_const mem_Icc subset_univ sum_le_sum_of_subset_of_nonneg sum_neg_distrib sum_pos card_range mem_coe card_le_card prod_congr prod_nonneg prod_le_prod₀ prod_mul_distrib card_le_univ)
open Real (log log_le_sub_one_of_pos log_div log_le_log log_mul log_pow exp exp_zero exp_pos rpow_pos_of_pos mul_rpow rpow_natCast rpow_mul log_rpow norm_eq_abs dist_eq)
open Matrix FDD
section path
variable (L:ℕ) [NeZero L]
abbrev Xt:=FSM.Tor L
variable {L} (Ξ:Finset (Finset (Xt L))) (hΞ:∀ (σ:Equiv.Perm (Xt L)), ∀ A∈Ξ, A.image σ∈Ξ) (ψ:Finset (Xt L)->ℝ)
include hΞ in
lemma sum_im (σ:Equiv.Perm (Xt L)) (F:Finset (Xt L)->ℝ):∑ C∈Ξ, F (C.image σ) = ∑ C∈Ξ, F C:=by
 refine Finset.sum_bij' (fun C _ => C.image σ) (fun C _ => C.image ((σ⁻¹:Equiv.Perm (Xt L)))) (fun C hC => hΞ σ C hC) (fun C hC => hΞ σ⁻¹ C hC)
  ?_ ?_ fun _ _ => rfl
 . intro C _; rw [<-im_mul]; simp
 . intro C _; rw [<-im_mul]; simp
noncomputable def Sd (d:Xt L):ℝ:=∑ x, ∑ C∈Ξ, (ψ C - ψ (C.image (Equiv.swap x (x+d))))^2
noncomputable def En:ℝ:=∑ C∈Ξ, ∑ e, (ψ C - ψ (C.image (FSM.tau L e)))^2
lemma En_nonneg:0<=En Ξ ψ:=sum_nonneg fun _ _ => sum_nonneg fun _ _ => sq_nonneg _
def un (i:Fin 3):Xt L:=fun j => if j = i then 1 else 0
lemma Sd_zero:Sd Ξ ψ 0 = 0:=by
 unfold Sd
 refine sum_eq_zero fun x _ => sum_eq_zero fun C _ => ?_
 rw [show x + 0 = x by ring, Equiv.swap_self]; simp
lemma Sd_un (i:Fin 3):Sd Ξ ψ (un i)<=En Ξ ψ:=by
 unfold Sd En
 rw [sum_comm]
 refine sum_le_sum fun C _ => ?_
 rw [Fintype.sum_prod_type]
 refine sum_le_sum fun x _ => ?_
 exact single_le_sum (f:=fun j => (ψ C - ψ (C.image (FSM.tau L (x, j))))^2) (fun _ _ => sq_nonneg _) (mem_univ i)
lemma Sd_neg (d:Xt L):Sd Ξ ψ (-d) = Sd Ξ ψ d:=by
 unfold Sd
 rw [<-Equiv.sum_comp (Equiv.addRight d)]
 refine sum_congr rfl fun x _ => sum_congr rfl fun C _ => ?_
 simp only [Equiv.coe_addRight, add_neg_cancel_right]
 rw [Equiv.swap_comm]
include hΞ in
lemma Sd_step (d e:Xt L) {n:ℝ} (hn:0 < n) :
  Sd Ξ ψ (d+e)<=(1+1/n) * Sd Ξ ψ d + 4*(1+n) * Sd Ξ ψ e:=by
 have h0:∀ d, 0<=Sd Ξ ψ d:=fun d => sum_nonneg fun _ _ => sum_nonneg fun _ _ => sq_nonneg _
 have hn1:0 < 1/n:=by positivity
 by_cases hd:d = 0
 . subst hd; rw [zero_add, Sd_zero]; nlinarith [h0 e]
 by_cases he:e = 0
 . subst he; rw [show d + 0 = d by ring, Sd_zero]; nlinarith [h0 d]
 by_cases hde:d + e = 0
 . rw [hde, Sd_zero]; have:=h0 d; have:=h0 e; positivity
 have key:∀ x, ∑ C∈Ξ, (ψ C - ψ (C.image (Equiv.swap x (x+(d+e)))))^2 <=
   (1+1/n) * ∑ C∈Ξ, (ψ C - ψ (C.image (Equiv.swap x (x+d))))^2 +
   4*(1+n) * ∑ C∈Ξ, (ψ C - ψ (C.image (Equiv.swap (x+d) (x+d+e))))^2:=by
  intro x
  set s1:=Equiv.swap x (x+d)
  set s2:=Equiv.swap (x+d) (x+d+e)
  have hs:Equiv.swap x (x+(d+e)) = s2 * (s1 * s2):=by
   have:=Equiv.swap_mul_swap_mul_swap (x:=x) (y:=x+d) (z:=x+d+e) (by simpa using hd)
    (by rw [add_assoc]; simpa using hde)
   rw [<-mul_assoc, this, Equiv.swap_comm, add_assoc]
  have p1:∀ C, (ψ C - ψ (C.image (Equiv.swap x (x+(d+e)))))^2 <=
    (1+1/n) * (ψ (C.image s2) - ψ ((C.image s2).image s1))^2 +
    2*(1+n) * (ψ C - ψ (C.image s2))^2 +
    2*(1+n) * (ψ (C.image (s1*s2)) - ψ ((C.image (s1*s2)).image s2))^2:=by
   intro C
   rw [hs, im_mul (s1*s2) s2]
   have e1:(C.image s2).image s1 = C.image (s1*s2):=(im_mul _ _ _).symm
   rw [e1]
   set a:=ψ C; set b:=ψ (C.image s2); set c:=ψ (C.image (s1*s2)); set f:=ψ ((C.image (s1*s2)).image s2)
   have h1:∀ u v:ℝ, (u+v)^2<=(1+1/n)*u^2 + (1+n)*v^2:=by
    intro u v
    have h2:0<=(1/n) * (u - n*v)^2:=by positivity
    have h3:(1/n) * (u - n*v)^2 = (1/n)*u^2 - 2*u*v + n*v^2:=by field_simp; ring
    nlinarith
   have h2:=h1 (b-c) ((a-b)+(c-f))
   have h3:((a-b)+(c-f))^2<=2*(a-b)^2+2*(c-f)^2:=by nlinarith [sq_nonneg ((a-b)-(c-f))]
   have h4:=mul_le_mul_of_nonneg_left h3 (show 0<=1+n by linarith)
   have h5:a - f = (b-c)+((a-b)+(c-f)):=by ring
   rw [h5]; nlinarith
  have p2:=sum_le_sum fun C (_:C∈Ξ) => p1 C
  rw [sum_add_distrib, sum_add_distrib, <-mul_sum, <-mul_sum, <-mul_sum,
   sum_im Ξ hΞ s2 fun C => (ψ C - ψ (C.image s1))^2,
   sum_im Ξ hΞ (s1*s2) fun C => (ψ C - ψ (C.image s2))^2] at p2
  linarith
 unfold Sd
 refine (sum_le_sum fun x _ => key x).trans (le_of_eq ?_)
 rw [sum_add_distrib, <-mul_sum, <-mul_sum]
 congr 2
 exact Equiv.sum_comp (Equiv.addRight d) fun x => ∑ C∈Ξ, (ψ C - ψ (C.image (Equiv.swap x (x+e))))^2
def Pn (n:ℕ) (d:Xt L):Prop:=Sd Ξ ψ d<=4*(n:ℝ)^2 * En Ξ ψ ∧ (n = 0->d = 0)
include hΞ in
lemma Pn_step (n:ℕ) (d e:Xt L) (h:Pn Ξ ψ n d) (he:Sd Ξ ψ e<=En Ξ ψ):Pn Ξ ψ (n+1) (d+e):=by
 refine ⟨?_, fun h => absurd h (by omega)⟩
 have hE:=En_nonneg Ξ ψ
 rcases Nat.eq_zero_or_pos n with h0 | h0
 . rw [h.2 h0, h0, zero_add]; push_cast; linarith
 have hn:(0:ℝ) < n:=by exact_mod_cast h0
 have h1:=Sd_step Ξ hΞ ψ d e hn
 have h2:=mul_le_mul_of_nonneg_left h.1 (show 0<=1+1/(n:ℝ) by positivity)
 have h3:=mul_le_mul_of_nonneg_left he (show 0<=4*(1+(n:ℝ)) by positivity)
 have h4:(1+1/(n:ℝ)) * (4*(n:ℝ)^2 * En Ξ ψ) + 4*(1+(n:ℝ)) * En Ξ ψ = 4*((n:ℝ)+1)^2 * En Ξ ψ:=by field_simp; ring
 push_cast; linarith
include hΞ in
lemma Pn_int (n:ℕ) (d:Xt L) (h:Pn Ξ ψ n d) (i:Fin 3) (k:ℤ) :
  Pn Ξ ψ (n + k.natAbs) (d + k • un i):=by
 have hu:Sd Ξ ψ (un i)<=En Ξ ψ:=Sd_un Ξ ψ i
 have hu':Sd Ξ ψ (-un i)<=En Ξ ψ:=by rw [Sd_neg]; exact hu
 have gen:∀ e:Xt L, Sd Ξ ψ e<=En Ξ ψ->∀ m:ℕ, Pn Ξ ψ (n+m) (d + m • e):=by
  intro e he m
  induction m with
  | zero => simpa using h
  | succ m ih =>
   have:=Pn_step Ξ hΞ ψ _ _ e ih he
   rw [show n + (m+1) = n+m+1 by ring, succ_nsmul, <-add_assoc]; exact this
 rcases Int.natAbs_eq k with hk | hk
 . have:=gen _ hu k.natAbs
   rw [<-natCast_zsmul, <-hk] at this; exact this
 . have:=gen _ hu' k.natAbs
   rw [smul_neg, <-natCast_zsmul, <-neg_smul, <-hk] at this; exact this
include hΞ in
lemma Sd_box (w:ℕ) (k:Fin 3->ℤ) (hk:∀ i, |k i|<=w) :
  Sd Ξ ψ (fun i => (k i:ZMod L))<=36*(w:ℝ)^2 * En Ξ ψ:=by
 have h0:Pn Ξ ψ 0 (0:Xt L):=⟨by rw [Sd_zero]; simp, fun _ => rfl⟩
 have h1:=Pn_int Ξ hΞ ψ _ _ h0 0 (k 0)
 have h2:=Pn_int Ξ hΞ ψ _ _ h1 1 (k 1)
 have h3:=(Pn_int Ξ hΞ ψ _ _ h2 2 (k 2)).1
 have e:(0 + k 0 • un 0 + k 1 • un 1 + k 2 • un 2:Xt L) = fun i => (k i:ZMod L):=by
  funext i; fin_cases i <;> simp [un]
 rw [e] at h3
 refine h3.trans (mul_le_mul_of_nonneg_right ?_ (En_nonneg Ξ ψ))
 have hb:((0 + (k 0).natAbs + (k 1).natAbs + (k 2).natAbs:ℕ):ℝ)<=3*w:=by
  have a0:=abs_le.mp (hk 0); have a1:=abs_le.mp (hk 1); have a2:=abs_le.mp (hk 2)
  have:0 + (k 0).natAbs + (k 1).natAbs + (k 2).natAbs<=3*w:=by omega
  exact_mod_cast this
 have:=pow_le_pow_left₀ (Nat.cast_nonneg _) hb 2
 nlinarith
def near (w:ℕ) (x y:Xt L):Prop:=∀ i, |((y i).val:ℤ) - (x i).val|<=w
open Classical in
include hΞ in
theorem near_sum (w:ℕ):∑ x, ∑ y, (if near w x y then ∑ C∈Ξ, (ψ C - ψ (C.image (Equiv.swap x y)))^2 else 0) <=
  (2*(w:ℝ)+1)^3 * (36*(w:ℝ)^2 * En Ξ ψ):=by
 let box:Finset (Fin 3->ℤ):=Fintype.piFinset fun _ => Finset.Icc (-(w:ℤ)) w
 let D:Finset (Xt L):=box.image fun k i => (k i:ZMod L)
 have hc:(D.card:ℝ)<=(2*(w:ℝ)+1)^3:=by
  have h1:D.card<=box.card:=Finset.card_image_le
  have h2:box.card = (2*w+1)^3:=by
   simp only [box, Fintype.card_piFinset, Int.card_Icc, prod_const, card_univ, Fintype.card_fin]
   congr 1; omega
  rw [h2] at h1; exact_mod_cast h1
 have hb:∀ d∈D, Sd Ξ ψ d<=36*(w:ℝ)^2 * En Ξ ψ:=by
  intro d hd
  obtain ⟨k, hk, rfl⟩:=mem_image.mp hd
  exact Sd_box Ξ hΞ ψ w k fun i => abs_le.mpr (mem_Icc.mp (Fintype.mem_piFinset.mp hk i))
 have h1:∀ x y:Xt L, (if near w x y then ∑ C∈Ξ, (ψ C - ψ (C.image (Equiv.swap x y)))^2 else 0) <=
   if y - x∈D then ∑ C∈Ξ, (ψ C - ψ (C.image (Equiv.swap x y)))^2 else 0:=by
  intro x y
  have hs:0<=∑ C∈Ξ, (ψ C - ψ (C.image (Equiv.swap x y)))^2:=sum_nonneg fun _ _ => sq_nonneg _
  by_cases h:near w x y
  . rw [ite_eq_left h, ite_eq_left]
    refine mem_image.mpr ⟨fun i => ((y i).val:ℤ) - (x i).val, ?_, ?_⟩
    . exact Fintype.mem_piFinset.mpr fun i => mem_Icc.mpr (abs_le.mp (h i))
    . funext i; push_cast; simp
  . rw [ite_eq_right h]; split_ifs <;> [exact hs; exact le_rfl]
 refine (sum_le_sum fun x _ => sum_le_sum fun y _ => h1 x y).trans ?_
 have h2:∀ x:Xt L, ∑ y, (if y - x∈D then ∑ C∈Ξ, (ψ C - ψ (C.image (Equiv.swap x y)))^2 else 0) =
   ∑ d∈D, ∑ C∈Ξ, (ψ C - ψ (C.image (Equiv.swap x (x+d))))^2:=by
  intro x
  rw [<-Equiv.sum_comp (Equiv.addLeft x)]
  simp only [Equiv.coe_addLeft, add_sub_cancel_left]
  rw [<-Finset.sum_filter]; simp
 simp only [h2]
 rw [sum_comm]
 refine (sum_le_sum hb).trans ?_
 rw [sum_const, nsmul_eq_mul]
 exact mul_le_mul_of_nonneg_right hc (mul_nonneg (by positivity) (En_nonneg Ξ ψ))
lemma swap_im {X:Type} [DecidableEq X] (A:Finset X) {x y:X} (hx:x∈A) (hy:y ∉ A) :
  A.image (Equiv.swap x y) = insert y (A.erase x):=by
 ext z
 simp only [mem_image, mem_insert, mem_erase]
 constructor
 . rintro ⟨a, ha, rfl⟩
   by_cases h:a = x
   . subst h; left; simp
   . right
     have h2:a ≠ y:=fun h => hy (h ▸ ha)
     rw [Equiv.swap_apply_of_ne_of_ne h h2]; exact ⟨h, ha⟩
 . rintro (rfl | ⟨h, h'⟩)
   . exact ⟨x, hx, by simp⟩
   . exact ⟨z, h', Equiv.swap_apply_of_ne_of_ne h fun h2 => hy (h2 ▸ h')⟩
end path
theorem lsi_torus (L:ℕ) [NeZero L] (p:ℕ) {θ:ℝ} (hθ:0 < θ) (h1:θ * (L:ℝ)^3<=p)
  (h2:θ * (L:ℝ)^3<=(L:ℝ)^3 - p) (ψ:Finset (Xt L)->ℝ) :
  ent (Finset.univ.powersetCard p) (fun A => ψ A^2) <=
   (4000/θ) * (L:ℝ)^2 * En (Finset.univ.powersetCard p) ψ:=by
 classical
 have hL:(1:ℝ)<=L:=by exact_mod_cast Nat.one_le_iff_ne_zero.mpr (NeZero.ne L)
 have hcard:(Finset.univ:Finset (Xt L)).card = L^3:=by simp [ZMod.card]
 have h:=lsi (L^3) (Finset.univ:Finset (Xt L)) hcard p ψ
 have hΞ:∀ (σ:Equiv.Perm (Xt L)), ∀ A∈(Finset.univ:Finset (Xt L)).powersetCard p,
   A.image σ∈(Finset.univ:Finset (Xt L)).powersetCard p:=by
  intro σ A hA
  exact mem_powersetCard.mpr ⟨subset_univ _, by
   rw [Finset.card_image_of_injective _ σ.injective, (mem_powersetCard.mp hA).2]⟩
 have hE:=En_nonneg (Finset.univ.powersetCard p) ψ
 have hn:=near_sum (Finset.univ.powersetCard p) hΞ ψ L
 have hD:Dsl (Finset.univ:Finset (Xt L)) p ψ<=(2*(L:ℝ)+1)^3 * (36*(L:ℝ)^2 * En (Finset.univ.powersetCard p) ψ):=by
  refine le_trans ?_ hn
  have hnear:∀ x y:Xt L, near L x y:=by
   intro x y i
   have a1:=ZMod.val_lt (x i); have a2:=ZMod.val_lt (y i)
   rw [abs_le]; constructor <;> omega
  simp only [hnear, ite_true]
  rw [sum_congr rfl fun x _ => sum_comm, sum_comm]
  unfold Dsl
  refine sum_le_sum fun A _ => ?_
  have s1:∀ x∈A, ∑ y∈Finset.univ \ A, (ψ A - ψ (insert y (A.erase x)))^2 <=
    ∑ y, (ψ A - ψ (A.image (Equiv.swap x y)))^2:=by
   intro x hx
   refine le_trans (le_of_eq (sum_congr rfl fun y hy => ?_))
    (sum_le_sum_of_subset_of_nonneg (subset_univ (Finset.univ \ A)) fun _ _ _ => sq_nonneg _)
   rw [swap_im A hx (mem_sdiff.mp hy).2]
  exact (sum_le_sum s1).trans
   (sum_le_sum_of_subset_of_nonneg (subset_univ A) fun _ _ _ => sum_nonneg fun _ _ => sq_nonneg _)
 have hL3:(0:ℝ) < (L:ℝ)^3:=by positivity
 have b1:1/(p:ℝ)<=1/(θ*(L:ℝ)^3):=one_div_le_one_div_of_le (by positivity) h1
 have b2:1/((L:ℝ)^3-p)<=1/(θ*(L:ℝ)^3):=one_div_le_one_div_of_le (by positivity) h2
 push_cast at h
 have hD0:=Dsl_nonneg (Finset.univ:Finset (Xt L)) p ψ
 have b3:(2*(L:ℝ)+1)^3<=27*(L:ℝ)^3:=by
  have:=pow_le_pow_left₀ (by positivity) (show 2*(L:ℝ)+1<=3*L by linarith) 3
  calc _<=_:=this
   _ = _:=by ring
 set E:=En (Finset.univ.powersetCard p) ψ
 calc _<=_:=h
  _<=2*(1/(θ*(L:ℝ)^3) + 1/(θ*(L:ℝ)^3)) * Dsl (Finset.univ:Finset (Xt L)) p ψ:=
   mul_le_mul_of_nonneg_right (by linarith) hD0
  _<=2*(1/(θ*(L:ℝ)^3) + 1/(θ*(L:ℝ)^3)) * (27*(L:ℝ)^3 * (36*(L:ℝ)^2 * E)):=by
   refine mul_le_mul_of_nonneg_left (hD.trans ?_) (by positivity)
   exact mul_le_mul_of_nonneg_right b3 (by positivity)
  _ = (3888/θ) * (L:ℝ)^2 * E:=by field_simp; ring
  _<=_:=by
   refine mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right ?_ (by positivity)) hE
   exact div_le_div_of_nonneg_right (by norm_num) hθ.le
end FME
end
section
namespace FME
open Finset (sum_mul sum_le_sum single_le_sum sum_nonneg sum_comm sum_eq_zero_iff_of_nonneg sum_eq_zero sum_sub_distrib sum_div mul_sum sum_congr sum_add_distrib sum_product card_product mem_sigma mem_powersetCard card_erase_of_mem notMem_erase mem_insert_self insert_erase erase_insert mem_sdiff sum_image disjoint_left mem_image sum_const mem_erase mem_insert card_powersetCard card_eq_zero mem_range mem_product mem_filter mem_powerset empty_union union_empty inter_subset_right mem_union mem_inter induction_on prod_insert mem_univ card_univ prod_const mem_Icc subset_univ sum_le_sum_of_subset_of_nonneg sum_neg_distrib sum_pos card_range mem_coe card_le_card prod_congr prod_nonneg prod_le_prod₀ prod_mul_distrib card_le_univ)
open Real (log log_le_sub_one_of_pos log_div log_le_log log_mul log_pow exp exp_zero exp_pos rpow_pos_of_pos mul_rpow rpow_natCast rpow_mul log_rpow norm_eq_abs dist_eq)
open Matrix FDD Filter Topology
lemma el {a b q:ℝ} (ha:0 < a) (hb:0 < b) (hq:0 < q) (hq2:q<=1/2) :
  (1/q^2) * (a^(q/2) - b^(q/2))^2<=-((a^(q-1) - b^(q-1)) * (a-b)):=by
 wlog hab:b<=a generalizing a b
 . have:=this hb ha (le_of_lt (not_le.mp hab))
   calc _ = (1/q^2) * (b^(q/2) - a^(q/2))^2:=by ring
    _<=_:=this
    _ = _:=by ring
 set z:=Real.sqrt (a/b) with hz
 have hz1:1<=z:=by rw [hz, Real.one_le_sqrt, le_div_iff₀ hb]; linarith
 have hz0:0 < z:=by linarith
 have ea:a = b * z^2:=by rw [hz, Real.sq_sqrt (by positivity)]; field_simp
 have hbq:0 < b^q:=rpow_pos_of_pos hb _
 have e1:a^(q/2) = b^(q/2) * z^q:=by
  rw [ea, mul_rpow hb.le (by positivity), <-rpow_natCast z 2, <-rpow_mul hz0.le]
  congr 2; push_cast; ring
 have e2:(b^(q/2))^2 = b^q:=by rw [<-rpow_natCast, <-rpow_mul hb.le]; congr 1; push_cast; ring
 have e3:a^(q-1) = b^(q-1) * z^(2*(q-1)):=by
  rw [ea, mul_rpow hb.le (by positivity), <-rpow_natCast z 2, <-rpow_mul hz0.le]
  congr 2
 have e4:b^(q-1) * b = b^q:=by rw [Real.rpow_sub_one hb.ne']; field_simp
 have h1:z^q<=1 + q*(z-1):=by
  have:=rpow_one_add_le_one_add_mul_self (s:=z-1) (by linarith) hq.le (by linarith:q<=1)
  simpa using this
 have h2:1<=z^q:=Real.one_le_rpow hz1 hq.le
 have h3:z^(2*(q-1))<=1/z:=by
  rw [one_div, <-Real.rpow_neg_one]
  exact Real.rpow_le_rpow_of_exponent_le hz1 (by linarith)
 have h4:(1/q^2) * (z^q-1)^2<=(z-1)^2:=by
  rw [one_div, inv_mul_le_iff₀ (by positivity), <-mul_pow]
  exact pow_le_pow_left₀ (by linarith) (by linarith) 2
 have h5:(z-1)^2<=(1 - z^(2*(q-1))) * (z^2-1):=by
  have h6:(1 - 1/z) * (z^2-1) = (z-1)^2 * ((z+1)/z):=by field_simp; ring
  have h7:1<=(z+1)/z:=by rw [le_div_iff₀ hz0]; linarith
  calc (z-1)^2<=(z-1)^2 * ((z+1)/z):=le_mul_of_one_le_right (sq_nonneg _) h7
   _ = (1 - 1/z) * (z^2-1):=h6.symm
   _<=_:=mul_le_mul_of_nonneg_right (by linarith) (by nlinarith)
 calc (1/q^2) * (a^(q/2) - b^(q/2))^2 = b^q * ((1/q^2) * (z^q-1)^2):=by rw [e1, <-e2]; ring
  _<=b^q * ((1 - z^(2*(q-1))) * (z^2-1)):=mul_le_mul_of_nonneg_left (h4.trans h5) hbq.le
  _ = _:=by
   have hab':a - b = b*(z^2-1):=by linarith [ea]
   rw [e3, hab', <-e4]; ring
section rh
variable {X I:Type} [Fintype X] [DecidableEq X] [Fintype I]
variable (τ:I->Equiv.Perm X) (hτ:∀ i, ∃ a b, τ i = Equiv.swap a b)
variable (Ξ:Finset (Finset X)) (hΞ:∀ (σ:Equiv.Perm X), ∀ A∈Ξ, A.image σ∈Ξ) (hne:Ξ.Nonempty)
noncomputable def hh (g:Finset X->ℝ) (s:ℝ) (C:Finset X):ℝ:=∑ D, hk (GF τ) s C D * g D
lemma hh_pos (g:Finset X->ℝ) (hg:∀ C, 0 < g C) {s:ℝ} (hs:0<=s) (C:Finset X):0 < hh τ g s C:=by
 refine lt_of_le_of_ne (sum_nonneg fun D _ => mul_nonneg (PF_nonneg τ hs C D) (hg D).le) fun h => ?_
 have h1:=(sum_eq_zero_iff_of_nonneg fun D _ => mul_nonneg (PF_nonneg τ hs C D) (hg D).le).mp h.symm
 have h2:=PF_row τ s C
 rw [sum_eq_zero fun D hD => (mul_eq_zero.mp (h1 D hD)).resolve_right (hg D).ne'] at h2
 exact zero_ne_one h2
lemma hh_deriv (g:Finset X->ℝ) (s:ℝ) (C:Finset X) :
  HasDerivAt (fun s => hh τ g s C) (-((1/2) * ∑ i, (hh τ g s C - hh τ g s (C.image (τ i))))) s:=by
 have h:=HasDerivAt.fun_sum (u:=Finset.univ) fun D _ => (hk_deriv (GF τ) s C D).mul_const (g D)
 refine h.congr_deriv ?_
 have h2:=gen_mulVec (fun i (A:Finset X) => A.image (τ i)) (hh τ g s) C
 rw [<-h2]
 change _ = -((GF τ *ᵥ (hk (GF τ) s *ᵥ g)) C)
 rw [mulVec_mulVec]
 simp only [mulVec, dotProduct, neg_mul, sum_neg_distrib]
include hΞ hτ in
lemma symm_sum (u v:Finset X->ℝ) :
  ∑ C∈Ξ, u C * ((1/2) * ∑ i, (v C - v (C.image (τ i)))) =
   (1/4) * ∑ C∈Ξ, ∑ i, (u C - u (C.image (τ i))) * (v C - v (C.image (τ i))):=by
 have h:∀ i, ∑ C∈Ξ, u (C.image (τ i)) * (v (C.image (τ i)) - v C) = ∑ C∈Ξ, u C * (v C - v (C.image (τ i))):=by
  intro i
  have hi:=im_inv τ hτ i
  refine Finset.sum_bij' (fun C _ => C.image (τ i)) (fun C _ => C.image (τ i)) (fun C hC => hΞ _ C hC)
   (fun C hC => hΞ _ C hC) (fun C _ => hi C) (fun C _ => hi C) fun C _ => ?_
  have:=hi C
  beta_reduce at this
  rw [this]
 have h1:∑ C∈Ξ, ∑ i, (u C - u (C.image (τ i))) * (v C - v (C.image (τ i))) =
   2 * ∑ C∈Ξ, ∑ i, u C * (v C - v (C.image (τ i))):=by
  rw [two_mul]
  nth_rewrite 2 [sum_comm]
  rw [<-sum_congr rfl fun i _ => h i, sum_comm (s:=Finset.univ), <-sum_add_distrib]
  refine sum_congr rfl fun C _ => ?_
  rw [<-sum_add_distrib]
  exact sum_congr rfl fun i _ => by ring
 rw [h1, <-mul_assoc, mul_sum]
 refine sum_congr rfl fun C _ => ?_
 rw [mul_sum, mul_sum, mul_sum]
 exact sum_congr rfl fun i _ => by ring
include hτ hΞ hne in
lemma rh_mono {K:ℝ} (hK:∀ φ:Finset X->ℝ, ent Ξ (fun C => φ C^2) <=
   K * ∑ C∈Ξ, ∑ i, (φ C - φ (C.image (τ i)))^2) (hK0:0<=K)
  (g:Finset X->ℝ) (hg:∀ C, 0 < g C) {q κ u:ℝ} (hκ:0 < κ) (hκq:κ<=q) (hq:q<=1/2) (hu:0 < u)
  (hqu:4*K*q<=u) :
  log ((∑ C∈Ξ, g C^q)/Ξ.card)/q<=log ((∑ C∈Ξ, hh τ g u C^κ)/Ξ.card)/κ:=by
 let ρ:=(q-κ)/u
 have hρ:0<=ρ:=div_nonneg (by linarith) hu.le
 have hρK:ρ * K<=1/4:=by
  simp only [ρ]; rw [div_mul_eq_mul_div, div_le_iff₀ hu]; nlinarith
 let e:ℝ->ℝ:=fun s => q - ρ * s
 have he:∀ s∈Set.Icc 0 u, κ<=e s ∧ e s<=q:=by
  intro s hs
  have h1:ρ * s<=ρ * u:=mul_le_mul_of_nonneg_left hs.2 hρ
  have h2:ρ * u = q - κ:=by simp only [ρ]; field_simp
  have h3:=mul_nonneg hρ hs.1
  constructor <;> simp only [e] <;> linarith
 have hN:(0:ℝ) < Ξ.card:=by exact_mod_cast hne.card_pos
 let Z:ℝ->ℝ:=fun s => ∑ C∈Ξ, hh τ g s C^(e s)
 have hZ:∀ s, 0<=s->0 < Z s:=fun s hs =>
  sum_pos (fun C _ => rpow_pos_of_pos (hh_pos τ g hg hs C) _) hne
 let F:ℝ->ℝ:=fun s => log (Z s/Ξ.card)/e s
 let Z':ℝ->ℝ:=fun s => ∑ C∈Ξ, (-((1/2) * ∑ i, (hh τ g s C - hh τ g s (C.image (τ i)))) * e s * hh τ g s C^(e s - 1) +
  (-ρ) * hh τ g s C^(e s) * log (hh τ g s C))
 have hde:∀ s, HasDerivAt e (-ρ) s:=by
  intro s
  have:=((hasDerivAt_id s).const_mul ρ).const_sub q
  simpa [e] using this
 have hdZ:∀ s, 0<=s->HasDerivAt Z (Z' s) s:=fun s hs =>
  HasDerivAt.fun_sum fun C _ => (hh_deriv τ g s C).rpow (hde s) (hh_pos τ g hg hs C)
 have hdF:∀ s∈Set.Icc 0 u, HasDerivAt F ((Z' s/Z s * e s - log (Z s/Ξ.card) * (-ρ))/(e s)^2) s:=by
  intro s hs
  have h1:=((hdZ s hs.1).div_const (Ξ.card:ℝ)).log (div_pos (hZ s hs.1) hN).ne'
  have h2:=h1.div (hde s) (hκ.trans_le (he s hs).1).ne'
  refine h2.congr_deriv ?_
  congr 3
  have:=(hZ s hs.1).ne'
  field_simp
 have hpos:∀ s∈Set.Icc 0 u, 0<=(Z' s/Z s * e s - log (Z s/Ξ.card) * (-ρ))/(e s)^2:=by
  intro s hs
  refine div_nonneg ?_ (sq_nonneg _)
  have hz:=hZ s hs.1
  obtain ⟨h1, h2⟩:=he s hs
  set r:=e s with hr
  have hr0:0 < r:=hκ.trans_le h1
  have hp:=fun C => hh_pos τ g hg hs.1 C
  set h:=hh τ g s
  have hent:=hK fun C => h C^(r/2)
  have e2:∀ C, (h C^(r/2))^2 = h C^r:=by
   intro C; rw [<-rpow_natCast, <-rpow_mul (hp C).le]; congr 1; push_cast; ring
  have hen:ent Ξ (fun C => (h C^(r/2))^2) = r * ∑ C∈Ξ, h C^r * log (h C) - Z s * log (Z s/Ξ.card):=by
   unfold ent
   simp only [e2]
   rw [log_div hz.ne' hN.ne', mul_sum]
   have:∀ C, h C^r * log (h C^r) = r * (h C^r * log (h C)):=by
    intro C; rw [log_rpow (hp C)]; ring
   simp only [this]
   change _ - Z s * _ + Z s * _ = _
   ring
  rw [hen] at hent
  have hsy:=symm_sum τ hτ Ξ hΞ (fun C => h C^(r-1)) h
  have hel:(1/r^2) * ∑ C∈Ξ, ∑ i, (h C^(r/2) - h (C.image (τ i))^(r/2))^2 <=
    -∑ C∈Ξ, ∑ i, (h C^(r-1) - h (C.image (τ i))^(r-1)) * (h C - h (C.image (τ i))):=by
   rw [mul_sum, <-sum_neg_distrib]
   refine sum_le_sum fun C _ => ?_
   rw [mul_sum, <-sum_neg_distrib]
   exact sum_le_sum fun i _ => el (hp _) (hp _) hr0 (by linarith)
  set Q:=∑ C∈Ξ, ∑ i, (h C^(r/2) - h (C.image (τ i))^(r/2))^2
  have hQ:0<=Q:=sum_nonneg fun _ _ => sum_nonneg fun _ _ => sq_nonneg _
  have hZ':Z' s = -r * ∑ C∈Ξ, h C^(r-1) * ((1/2) * ∑ i, (h C - h (C.image (τ i)))) -
    ρ * ∑ C∈Ξ, h C^r * log (h C):=by
   simp only [Z']
   rw [mul_sum, mul_sum, <-sum_sub_distrib]
   exact sum_congr rfl fun C _ => by ring
  rw [hsy] at hZ'
  have goal:0<=Z' s * r + ρ * (Z s * log (Z s/Ξ.card)):=by
   have t1:Q<=r^2 * (-∑ C∈Ξ, ∑ i, (h C^(r-1) - h (C.image (τ i))^(r-1)) * (h C - h (C.image (τ i)))):=by
    rw [one_div, inv_mul_le_iff₀ (by positivity)] at hel; exact hel
   have t2:=mul_le_mul_of_nonneg_left hent hρ
   have t3:ρ * (K * Q)<=1/4 * Q:=by rw [<-mul_assoc]; exact mul_le_mul_of_nonneg_right hρK hQ
   rw [hZ']; nlinarith
  have:Z' s/Z s * r - log (Z s/Ξ.card) * (-ρ) = (Z' s * r + ρ * (Z s * log (Z s/Ξ.card)))/Z s:=by
   field_simp; ring
  rw [this]; exact div_nonneg goal hz.le
 have hm:MonotoneOn F (Set.Icc 0 u):=by
  refine monotoneOn_of_deriv_nonneg (convex_Icc 0 u) (fun s hs => (hdF s hs).continuousAt.continuousWithinAt)
   (fun s hs => (hdF s (interior_subset hs)).differentiableAt.differentiableWithinAt) fun s hs => ?_
  rw [(hdF s (interior_subset hs)).deriv]; exact hpos s (interior_subset hs)
 have h:=hm (Set.left_mem_Icc.mpr hu.le) (Set.right_mem_Icc.mpr hu.le) hu.le
 have e0:e 0 = q:=by simp [e]
 have eu:e u = κ:=by simp only [e, ρ]; field_simp; ring
 have h0:∀ C, hh τ g 0 C = g C:=by
  intro C; simp only [hh, hk_zero, Matrix.one_apply, ite_mul, one_mul, zero_mul]; simp
 simp only [F, Z, e0, eu, h0] at h
 exact h
include hτ hΞ hne in
theorem rh {K:ℝ} (hK:∀ φ:Finset X->ℝ, ent Ξ (fun C => φ C^2) <=
   K * ∑ C∈Ξ, ∑ i, (φ C - φ (C.image (τ i)))^2) (hK0:0<=K)
  (g:Finset X->ℝ) (hg:∀ C, 0 < g C) {q u:ℝ} (hq0:0 < q) (hq:q<=1/2) (hu:0 < u)
  (hqu:4*K*q<=u) :
  log ((∑ C∈Ξ, g C^q)/Ξ.card)/q<=(∑ C∈Ξ, log (hh τ g u C))/Ξ.card:=by
 have hN:(0:ℝ) < Ξ.card:=by exact_mod_cast hne.card_pos
 have hp:=fun C => hh_pos τ g hg hu.le C
 have h1:∀ᶠ κ in 𝓝[>] (0:ℝ), log ((∑ C∈Ξ, g C^q)/Ξ.card)/q <=
   (∑ C∈Ξ, log (hh τ g u C) * hh τ g u C^κ)/Ξ.card:=by
  filter_upwards [Ioo_mem_nhdsGT hq0] with κ hκ
  refine (rh_mono τ hτ Ξ hΞ hne hK hK0 g hg hκ.1 hκ.2.le hq hu hqu).trans ?_
  have hz:0 < ∑ C∈Ξ, hh τ g u C^κ:=sum_pos (fun C _ => rpow_pos_of_pos (hp C) _) hne
  have h2:=log_le_sub_one_of_pos (div_pos hz hN)
  rw [div_le_iff₀ hκ.1]
  refine h2.trans ?_
  have h3:(∑ C∈Ξ, hh τ g u C^κ)/Ξ.card - 1 = (∑ C∈Ξ, (hh τ g u C^κ - 1))/Ξ.card:=by
   rw [sum_sub_distrib, sum_const, nsmul_eq_mul, mul_one]; field_simp
  rw [h3, div_mul_eq_mul_div, sum_mul]
  refine div_le_div_of_nonneg_right (sum_le_sum fun C _ => ?_) hN.le
  have h4:=Real.add_one_le_exp (-(κ * log (hh τ g u C)))
  have h5:hh τ g u C^κ = exp (κ * log (hh τ g u C)):=by rw [Real.rpow_def_of_pos (hp C), mul_comm]
  have h6:=mul_le_mul_of_nonneg_right h4 (exp_pos (κ * log (hh τ g u C))).le
  rw [<-Real.exp_add, neg_add_cancel, exp_zero] at h6
  rw [h5]; linarith
 have h2:Tendsto (fun κ:ℝ => (∑ C∈Ξ, log (hh τ g u C) * hh τ g u C^κ)/Ξ.card) (𝓝[>] 0)
   (𝓝 ((∑ C∈Ξ, log (hh τ g u C))/Ξ.card)):=by
  have:(∑ C∈Ξ, log (hh τ g u C)) = ∑ C∈Ξ, log (hh τ g u C) * hh τ g u C^(0:ℝ):=by simp
  rw [this]
  refine Tendsto.div_const (tendsto_finsetSum _ fun C _ => Tendsto.const_mul _ ?_) _
  exact ((Real.continuousAt_const_rpow (hp C).ne').tendsto).mono_left nhdsWithin_le_nhds
 exact ge_of_tendsto h2 h1
end rh
end FME
end
section
namespace FME
open Finset (sum_mul sum_le_sum single_le_sum sum_nonneg sum_comm sum_eq_zero_iff_of_nonneg sum_eq_zero sum_sub_distrib sum_div mul_sum sum_congr sum_add_distrib sum_product card_product mem_sigma mem_powersetCard card_erase_of_mem notMem_erase mem_insert_self insert_erase erase_insert mem_sdiff sum_image disjoint_left mem_image sum_const mem_erase mem_insert card_powersetCard card_eq_zero mem_range mem_product mem_filter mem_powerset empty_union union_empty inter_subset_right mem_union mem_inter induction_on prod_insert mem_univ card_univ prod_const mem_Icc subset_univ sum_le_sum_of_subset_of_nonneg sum_neg_distrib sum_pos card_range mem_coe card_le_card prod_congr prod_nonneg prod_le_prod₀ prod_mul_distrib card_le_univ)
open Real (log log_le_sub_one_of_pos log_div log_le_log log_mul log_pow exp exp_zero exp_pos rpow_pos_of_pos mul_rpow rpow_natCast rpow_mul log_rpow norm_eq_abs dist_eq)
open Matrix FDD
lemma fact_pow (a j:ℕ):a^j * a.factorial<=a^a * j.factorial:=by
 rcases le_total a j with h | h
 . obtain ⟨k, rfl⟩:=Nat.exists_eq_add_of_le h
   have h1:=Nat.factorial_mul_pow_le_factorial (m:=a) (n:=k)
   have h2:a^k<=(a+1)^k:=Nat.pow_le_pow_left (Nat.le_succ a) k
   calc a^(a+k) * a.factorial = a^a * (a.factorial * a^k):=by ring
    _<=a^a * (a.factorial * (a+1)^k):=Nat.mul_le_mul_left _ (Nat.mul_le_mul_left _ h2)
    _<=_:=Nat.mul_le_mul_left _ h1
 . obtain ⟨k, rfl⟩:=Nat.exists_eq_add_of_le h
   have h1:=Nat.factorial_mul_descFactorial (n:=j+k) (k:=k) (by omega)
   have h2:=Nat.descFactorial_le_pow (j+k) k
   rw [Nat.add_sub_cancel] at h1
   calc (j+k)^j * (j+k).factorial = (j+k)^j * (j.factorial * (j+k).descFactorial k):=by rw [h1]
    _<=(j+k)^j * (j.factorial * (j+k)^k):=Nat.mul_le_mul_left _ (Nat.mul_le_mul_left _ h2)
    _ = _:=by ring
lemma mode (a b:ℕ):(1:ℝ)<=((a+b:ℕ):ℝ) * 0 + (((a+b:ℕ):ℝ)+1) * ((a+b).choose a * ((a:ℝ)/((a+b:ℕ):ℝ))^a * ((b:ℝ)/((a+b:ℕ):ℝ))^b):=by
 have h1:∀ j∈Finset.range (a+b+1), (a:ℝ)^j * (b:ℝ)^(a+b-j) * ((a+b).choose j:ℝ)<=(a:ℝ)^a * (b:ℝ)^b * ((a+b).choose a:ℝ):=by
  intro j hj
  have hj:j<=a+b:=Nat.lt_succ_iff.mp (mem_range.mp hj)
  have f1:=fact_pow a j
  have f2:=fact_pow b (a+b-j)
  have c1:=Nat.choose_mul_factorial_mul_factorial hj
  have c2:=Nat.choose_mul_factorial_mul_factorial (show a<=a+b by omega)
  rw [Nat.add_sub_cancel_left] at c2
  have f3:=Nat.mul_le_mul f1 f2
  have hpos:0 < (j.factorial * (a+b-j).factorial) * (a.factorial * b.factorial):=by positivity
  have h:a^j * b^(a+b-j) * (a+b).choose j<=a^a * b^b * (a+b).choose a:=by
   refine Nat.le_of_mul_le_mul_right ?_ hpos
   calc a^j * b^(a+b-j) * (a+b).choose j * ((j.factorial * (a+b-j).factorial) * (a.factorial * b.factorial))
     = ((a+b).choose j * j.factorial * (a+b-j).factorial) * ((a^j * a.factorial) * (b^(a+b-j) * b.factorial)):=by ring
    _<=((a+b).choose j * j.factorial * (a+b-j).factorial) * ((a^a * j.factorial) * (b^b * (a+b-j).factorial)):=
     Nat.mul_le_mul_left _ f3
    _ = ((a+b).choose a * a.factorial * b.factorial) * ((a^a * j.factorial) * (b^b * (a+b-j).factorial)):=by rw [c1, c2]
    _ = _:=by ring
  exact_mod_cast h
 have h2:=sum_le_sum h1
 rw [<-add_pow, sum_const, card_range, nsmul_eq_mul] at h2
 rcases Nat.eq_zero_or_pos (a+b) with h0 | h0
 . have:a = 0:=by omega
   have:b = 0:=by omega
   subst_vars; simp
 have hv:(0:ℝ) < ((a+b:ℕ):ℝ):=by exact_mod_cast h0
 rw [mul_zero, zero_add, div_pow, div_pow]
 have e:(((a+b:ℕ):ℝ)+1) * ((a+b).choose a * ((a:ℝ)^a/((a+b:ℕ):ℝ)^a) * ((b:ℝ)^b/((a+b:ℕ):ℝ)^b)) =
   ((a+b+1:ℕ):ℝ) * ((a:ℝ)^a * (b:ℝ)^b * ((a+b).choose a:ℝ))/((a+b:ℕ):ℝ)^(a+b):=by
  rw [pow_add]; push_cast; field_simp
 rw [e, le_div_iff₀ (by positivity), one_mul]
 push_cast at h2 ⊢; exact h2
section blk
variable (L M:ℕ) [NeZero L] [NeZero M]
lemma blk_lt (a:ZMod L):a.val * M / L < M:=by
 rw [Nat.div_lt_iff_lt_mul (Nat.pos_of_ne_zero (NeZero.ne L)), mul_comm]
 exact Nat.mul_lt_mul_of_pos_left (ZMod.val_lt a) (Nat.pos_of_ne_zero (NeZero.ne M))
def bi (x:Xt L):Fin 3->Fin M:=fun i => ⟨(x i).val * M / L, blk_lt L M (x i)⟩
def Bk (b:Fin 3->Fin M):Finset (Xt L):=Finset.univ.filter fun x => bi L M x = b
lemma Bk_disj (b c:Fin 3->Fin M) (h:b ≠ c):Disjoint (Bk L M b) (Bk L M c):=by
 rw [disjoint_left]
 intro x hx hy
 exact h ((mem_filter.mp hx).2.symm.trans (mem_filter.mp hy).2)
lemma Bk_univ:(Finset.univ:Finset (Fin 3->Fin M)).biUnion (Bk L M) = Finset.univ:=by
 ext x; simp [Bk]
lemma Bk_near (b:Fin 3->Fin M) (x y:Xt L) (hx:x∈Bk L M b) (hy:y∈Bk L M b):near (L/M) x y:=by
 intro i
 have hL:=Nat.pos_of_ne_zero (NeZero.ne L)
 have hM:=Nat.pos_of_ne_zero (NeZero.ne M)
 have h:(x i).val * M / L = (y i).val * M / L:=by
  have h1:=(mem_filter.mp hx).2.trans (mem_filter.mp hy).2.symm
  exact congrArg Fin.val (congrFun h1 i)
 set c:=(x i).val * M / L
 have a1:=Nat.div_mul_le_self ((x i).val * M) L
 have a2:=Nat.lt_div_mul_add (a:=(x i).val * M) hL
 have b1:=Nat.div_mul_le_self ((y i).val * M) L
 have b2:=Nat.lt_div_mul_add (a:=(y i).val * M) hL
 rw [<-h] at b1 b2
 change c * L<=_ at a1
 change _ < c * L + L at a2
 have k1:(x i).val - (y i).val<=L/M:=by
  rw [Nat.le_div_iff_mul_le hM, Nat.sub_mul]; omega
 have k2:(y i).val - (x i).val<=L/M:=by
  rw [Nat.le_div_iff_mul_le hM, Nat.sub_mul]; omega
 rw [abs_le]; constructor <;> omega
lemma Bk_card (b:Fin 3->Fin M):(L/M)^3<=(Bk L M b).card:=by
 have hL:=Nat.pos_of_ne_zero (NeZero.ne L)
 have hM:=Nat.pos_of_ne_zero (NeZero.ne M)
 have e:Bk L M b = Fintype.piFinset fun i => (Finset.univ:Finset (ZMod L)).filter fun a => a.val * M / L = (b i).val:=by
  ext x
  simp only [Bk, mem_filter, mem_univ, true_and, Fintype.mem_piFinset]
  constructor
  . intro h i; exact congrArg Fin.val (congrFun h i)
  . intro h; funext i; exact Fin.ext (h i)
 rw [e, Fintype.card_piFinset]
 calc (L/M)^3 = ∏ _i:Fin 3, L/M:=by simp
  _<=_:=Finset.prod_le_prod' fun i _ => ?_
 set c:=(b i).val
 have hc:c < M:=(b i).isLt
 let a0:=(c*L + (M-1))/M
 have h0:c*L<=a0 * M:=by
  have:=Nat.lt_div_mul_add (a:=c*L + (M-1)) hM
  simp only [a0]; omega
 have h1:a0 * M<=c*L + (M-1):=Nat.div_mul_le_self _ _
 have hlt:∀ j < L/M, (a0+j) * M < c*L + L:=by
  intro j hj
  have h3:(j+1) * M<=L:=(Nat.mul_le_mul_right M hj).trans (Nat.div_mul_le_self L M)
  have e1:(a0+j)*M = a0*M + j*M:=by ring
  have e2:(j+1)*M = j*M+M:=by ring
  omega
 have hval:∀ j < L/M, a0 + j < L:=by
  intro j hj
  have h3:=hlt j hj
  have h4:c*L + L<=M * L:=by
   calc c*L+L = (c+1)*L:=by ring
    _<=_:=Nat.mul_le_mul_right _ hc
  by_contra h5
  push Not at h5
  have:=Nat.mul_le_mul_right M h5
  nlinarith
 calc L/M = ((Finset.range (L/M)).image fun j => ((a0+j:ℕ):ZMod L)).card:=by
       rw [Finset.card_image_of_injOn, card_range]
       intro i hi j hj h
       have hi:=mem_range.mp (mem_coe.mp hi)
       have hj:=mem_range.mp (mem_coe.mp hj)
       have:=congrArg ZMod.val h
       simp only [ZMod.val_natCast_of_lt (hval i hi), ZMod.val_natCast_of_lt (hval j hj)] at this
       omega
  _<=_:=card_le_card ?_
 intro z hz
 obtain ⟨j, hj, rfl⟩:=mem_image.mp hz
 have hj:=mem_range.mp hj
 refine mem_filter.mpr ⟨mem_univ _, ?_⟩
 rw [ZMod.val_natCast_of_lt (hval j hj)]
 refine Nat.div_eq_of_lt_le ?_ ?_
 . calc c*L<=a0*M:=h0
    _<=(a0+j)*M:=Nat.mul_le_mul_right _ (Nat.le_add_right _ _)
 . calc _ < c*L+L:=hlt j hj
    _ = (c+1)*L:=by ring
end blk
section jensen
variable {α:Type}
lemma ent_low (s:Finset α) (ψ:α->ℝ) (hψ:∀ a, 0<=ψ a) {Λ:ℝ} (hΛ:0 < Λ)
  (h:(∑ a∈s, ψ a)^2<=Λ * s.card) :
  (∑ a∈s, ψ a^2) * log (∑ a∈s, ψ a^2) - (∑ a∈s, ψ a^2) * log Λ<=ent s fun a => ψ a^2:=by
 set G:=∑ a∈s, ψ a^2 with hG
 set P:=∑ a∈s, ψ a with hP
 have hG0:0<=G:=sum_nonneg fun _ _ => sq_nonneg _
 rcases hG0.eq_or_lt with h0 | h0
 . have h1:∀ a∈s, ψ a^2 = 0:=(sum_eq_zero_iff_of_nonneg fun a _ => sq_nonneg _).mp h0.symm
   have e:∑ a∈s, ψ a^2 * log (ψ a^2) = 0:=sum_eq_zero fun a ha => by rw [h1 a ha, zero_mul]
   unfold ent
   rw [e, <-hG, <-h0]; simp
 have hP0:0 < P:=by
  refine lt_of_le_of_ne (sum_nonneg fun a _ => hψ a) fun h1 => ?_
  have h2:=(sum_eq_zero_iff_of_nonneg fun a _ => hψ a).mp h1.symm
  have:G = 0:=sum_eq_zero fun a ha => by rw [h2 a ha]; norm_num
  exact h0.ne' this
 have hc:(0:ℝ) < s.card:=by
  by_contra h1
  have:(s.card:ℝ) = 0:=le_antisymm (not_lt.mp h1) (Nat.cast_nonneg _)
  have:s = ∅:=card_eq_zero.mp (by exact_mod_cast this)
  rw [hG, this] at h0; simp at h0
 have h1:∀ a∈s, ψ a^2 * (log G - log P) - ψ a * G/P + ψ a^2<=ψ a^2 * log (ψ a):=by
  intro a _
  rcases (hψ a).eq_or_lt with h2 | h2
  . rw [<-h2]; simp
  have h3:=log_le_sub_one_of_pos (show 0 < G/(P*ψ a) by positivity)
  rw [log_div h0.ne' (by positivity), log_mul hP0.ne' h2.ne'] at h3
  have h4:=mul_le_mul_of_nonneg_left h3 (sq_nonneg (ψ a))
  have h5:ψ a^2 * (G/(P*ψ a) - 1) = ψ a * G/P - ψ a^2:=by field_simp
  rw [h5] at h4; linarith
 have h2:=sum_le_sum h1
 rw [sum_add_distrib, sum_sub_distrib, <-sum_mul, <-sum_div, <-sum_mul, <-hG, <-hP] at h2
 have h3:P * G/P = G:=by field_simp
 rw [h3] at h2
 have h4:=log_le_log (by positivity) h
 rw [log_pow, log_mul hΛ.ne' hc.ne'] at h4
 have h5:=mul_le_mul_of_nonneg_left h4 h0.le
 have h6:∑ a∈s, ψ a^2 * log (ψ a^2) = 2 * ∑ a∈s, ψ a^2 * log (ψ a):=by
  rw [mul_sum]
  exact sum_congr rfl fun a _ => by rw [log_pow]; push_cast; ring
 unfold ent
 rw [h6, <-hG]
 push_cast at h5
 nlinarith
lemma ent_split {ι:Type} (Y:Finset ι) (hne:Y.Nonempty) (G:ι->ℝ) (hG:∀ a, 0<=G a) (hf:0 < ∑ a∈Y, G a) :
  (∑ a∈Y, G a) * (log (∑ a∈Y, G a) - log Y.card)<=∑ a∈Y, G a * log (G a):=by
 have hc:(0:ℝ) < Y.card:=by exact_mod_cast hne.card_pos
 set f:=∑ a∈Y, G a with hfd
 have h1:=sum_le_sum fun a (_:a∈Y) => gibbs (hG a) (div_pos hf hc).le fun h => absurd h (div_pos hf hc).ne'
 rw [sum_sub_distrib, sum_sub_distrib, <-sum_mul, sum_const, nsmul_eq_mul,
  log_div hf.ne' hc.ne', <-hfd] at h1
 have:(Y.card:ℝ) * (f/Y.card) = f:=by field_simp
 rw [this] at h1; linarith
end jensen
section up
variable {L:ℕ} [NeZero L] (M:ℕ) [NeZero M]
lemma tau_sw (e:Xt L × Fin 3):∃ a b, FSM.tau L e = Equiv.swap a b:=⟨_, _, rfl⟩
noncomputable def vb (L M:ℕ) [NeZero L] [NeZero M] (b:Fin 3->Fin M):ℕ:=(Bk L M b).card
lemma cls_mem (a:(Fin 3->Fin M)->ℕ) (C:Finset (Xt L)) :
  C∈cls (Bk L M) Finset.univ a ↔ ∀ b, (C ∩ Bk L M b).card = a b:=by
 simp [cls, Bk_univ]
lemma sum_blocks (φ:(Fin 3->Fin M)->ℝ) (C:Finset (Xt L)) :
  ∏ x∈C, φ (bi L M x) = ∏ b, φ b ^ (C ∩ Bk L M b).card:=by
 rw [<-Finset.prod_fiberwise (s:=C) (g:=bi L M)]
 refine prod_congr rfl fun b _ => ?_
 have:C.filter (fun x => bi L M x = b) = C ∩ Bk L M b:=by
  ext x; simp [Bk]
 rw [prod_congr rfl fun x hx => by rw [(mem_filter.mp hx).2], prod_const, this]
lemma sum_card (C:Finset (Xt L)):∑ b, (C ∩ Bk L M b).card = C.card:=by
 rw [Finset.card_eq_sum_card_fiberwise (f:=bi L M) (t:=Finset.univ) fun _ _ => mem_coe.mpr (mem_univ _)]
 refine sum_congr rfl fun b _ => ?_
 congr 1; ext x; simp [Bk]
lemma cls_prob {t:ℝ} (ht:0<=t) (A:Finset (Xt L)) (a:(Fin 3->Fin M)->ℕ) {m1:ℝ} (hm:0 < m1)
  (hρ:∀ y, ∑ x∈A, hk (G1 (FSM.tau L)) t x y<=m1) :
  (∑ C∈cls (Bk L M) Finset.univ a, hk (GF (FSM.tau L)) t A C) * ∏ b, ((a b:ℝ)/vb L M b)^(a b)<=m1^A.card:=by
 let φ:(Fin 3->Fin M)->ℝ:=fun b => (a b:ℝ)/vb L M b
 have hφ:∀ b, 0<=φ b:=fun b => by positivity
 by_cases h0:∀ C∈cls (Bk L M) Finset.univ a, hk (GF (FSM.tau L)) t A C = 0
 . rw [sum_eq_zero h0, zero_mul]; positivity
 push Not at h0
 obtain ⟨C0, hC0, hC1⟩:=h0
 have hcard:C0.card = A.card:=by
  by_contra h; exact hC1 (PF_card _ t A C0 h)
 have hsum:∑ b, a b = A.card:=by
  rw [<-hcard, <-sum_card M C0]
  exact sum_congr rfl fun b _ => (((cls_mem M a C0).mp hC0) b).symm
 have hl:=lig (FSM.tau L) tau_sw ht (fun x => φ (bi L M x)) (fun x => hφ _) A
 have h1:(∑ C∈cls (Bk L M) Finset.univ a, hk (GF (FSM.tau L)) t A C) * ∏ b, φ b^(a b) <=
   ∑ C, hk (GF (FSM.tau L)) t A C * ∏ x∈C, φ (bi L M x):=by
  rw [sum_mul]
  refine le_trans (le_of_eq (sum_congr rfl fun C hC => ?_)) (sum_le_sum_of_subset_of_nonneg
   (subset_univ _) fun C _ _ => mul_nonneg (PF_nonneg _ ht A C) (prod_nonneg fun x _ => hφ _))
  rw [sum_blocks]
  congr 1
  exact prod_congr rfl fun b _ => by rw [(cls_mem M a C).mp hC b]
 refine h1.trans (hl.trans ?_)
 set z:Xt L->ℝ:=fun x => ∑ y, hk (G1 (FSM.tau L)) t x y * φ (bi L M y) with hz
 have hz0:∀ x, 0<=z x:=fun x => sum_nonneg fun y _ => mul_nonneg (P1_nonneg _ ht _ _) (hφ _)
 have h2:∑ y:Xt L, φ (bi L M y) = A.card:=by
  rw [<-Finset.sum_fiberwise (g:=bi L M)]
  have:∀ b, ∑ y∈Finset.univ.filter (fun y:Xt L => bi L M y = b), φ (bi L M y) = a b:=by
   intro b
   rw [sum_congr rfl fun x hx => by rw [(mem_filter.mp hx).2], sum_const, nsmul_eq_mul]
   change (vb L M b:ℝ) * ((a b:ℝ)/vb L M b) = a b
   by_cases hv:(vb L M b:ℝ) = 0
   . have h3:vb L M b = 0:=by exact_mod_cast hv
     have h4:(C0 ∩ Bk L M b).card<=vb L M b:=card_le_card inter_subset_right
     rw [(cls_mem M a C0).mp hC0 b, h3] at h4
     rw [hv, zero_mul, Nat.le_zero.mp h4]; simp
   . field_simp
  simp only [this]
  exact_mod_cast hsum
 have h3:∑ x∈A, z x<=m1 * A.card:=by
  rw [hz, sum_comm, <-h2, mul_sum]
  refine sum_le_sum fun y _ => ?_
  rw [<-sum_mul]
  exact mul_le_mul_of_nonneg_right (hρ y) (hφ _)
 calc ∏ x∈A, z x<=∏ x∈A, m1 * exp (z x/m1 - 1):=by
       refine prod_le_prod₀ (fun x _ => hz0 x) fun x _ => ?_
       have:=Real.add_one_le_exp (z x/m1 - 1)
       have h4:z x = m1 * (z x/m1):=by field_simp
       conv_lhs => rw [h4]
       exact mul_le_mul_of_nonneg_left (by linarith) hm.le
  _ = m1^A.card * exp ((∑ x∈A, z x)/m1 - A.card):=by
   rw [prod_mul_distrib, prod_const, <-Real.exp_sum]
   congr 2
   rw [sum_sub_distrib, sum_div]; simp
  _<=m1^A.card * 1:=by
   refine mul_le_mul_of_nonneg_left (Real.exp_le_one_iff.mpr ?_) (by positivity)
   have:(∑ x∈A, z x)/m1<=A.card:=by rw [div_le_iff₀ hm]; linarith
   linarith
  _ = _:=mul_one _
lemma cls_compl (t:ℝ) (A:Finset (Xt L)) (a:(Fin 3->Fin M)->ℕ) (ha:∀ b, a b<=vb L M b) :
  ∑ C∈cls (Bk L M) Finset.univ a, hk (GF (FSM.tau L)) t A C =
   ∑ C∈cls (Bk L M) Finset.univ (fun b => vb L M b - a b), hk (GF (FSM.tau L)) t Aᶜ C:=by
 have hc:∀ (C:Finset (Xt L)) b, (Cᶜ ∩ Bk L M b).card = vb L M b - (C ∩ Bk L M b).card:=by
  intro C b
  have:Cᶜ ∩ Bk L M b = Bk L M b \ (C ∩ Bk L M b):=by ext x; simp; tauto
  rw [this, Finset.card_sdiff_of_subset inter_subset_right]; rfl
 refine Finset.sum_bij' (fun C _ => Cᶜ) (fun C _ => Cᶜ) ?_ ?_ ?_ ?_ ?_
 . intro C hC; rw [cls_mem] at hC ⊢; intro b; rw [hc, hC]
 . intro C hC; rw [cls_mem] at hC ⊢; intro b; rw [hc, hC]; have:=ha b; omega
 . intro C _; exact compl_compl C
 . intro C _; exact compl_compl C
 . intro C _; exact (PF_compl _ tau_sw t A C).symm
noncomputable def Lam (L M:ℕ) [NeZero L] [NeZero M] (m1 m2:ℝ) (p:ℕ):ℝ:=
 m1^p * m2^(L^3-p) * ∏ b:Fin 3->Fin M, ((vb L M b:ℝ)+1)
lemma cls_sq {t:ℝ} (ht:0<=t) (A:Finset (Xt L)) (a:(Fin 3->Fin M)->ℕ) {m1 m2:ℝ} (hm1:0 < m1) (hm2:0 < m2)
  (hρ1:∀ y, ∑ x∈A, hk (G1 (FSM.tau L)) t x y<=m1) (hρ2:∀ y, ∑ x∈Aᶜ, hk (G1 (FSM.tau L)) t x y<=m2) :
  (∑ C∈cls (Bk L M) Finset.univ a, hk (GF (FSM.tau L)) t A C)^2 <=
   Lam L M m1 m2 A.card * (cls (Bk L M) Finset.univ a).card:=by
 have hΛ:0 < Lam L M m1 m2 A.card:=by unfold Lam; positivity
 by_cases ha:∀ b, a b<=vb L M b
 swap
 . have:cls (Bk L M) Finset.univ a = ∅:=by
    rw [Finset.eq_empty_iff_forall_notMem]
    intro C hC
    rw [cls_mem] at hC
    exact ha fun b => (hC b) ▸ card_le_card inter_subset_right
   rw [this]; simp
 have h1:=cls_prob M ht A a hm1 hρ1
 have h2:=cls_prob M ht Aᶜ (fun b => vb L M b - a b) hm2 hρ2
 rw [<-cls_compl M t A a ha] at h2
 have hAc:Aᶜ.card = L^3 - A.card:=by rw [Finset.card_compl]; simp [ZMod.card]
 rw [hAc] at h2
 set P:=∑ C∈cls (Bk L M) Finset.univ a, hk (GF (FSM.tau L)) t A C
 have hP:0<=P:=sum_nonneg fun C _ => PF_nonneg _ ht A C
 have h3:(1:ℝ)<=∏ b, (((vb L M b:ℝ)+1) * ((vb L M b).choose (a b) * ((a b:ℝ)/vb L M b)^(a b) *
   (((vb L M b - a b:ℕ):ℝ)/vb L M b)^(vb L M b - a b))):=by
  refine Finset.one_le_prod₀ fun b _ => ?_
  have:=mode (a b) (vb L M b - a b)
  rw [Nat.add_sub_cancel' (ha b), mul_zero, zero_add] at this
  exact this
 have hcc:((cls (Bk L M) Finset.univ a).card:ℝ) = ∏ b, ((vb L M b).choose (a b):ℝ):=card_cls _ (Bk_disj L M) _ a
 have h4:=mul_le_mul h1 h2 (mul_nonneg hP (prod_nonneg fun b _ => by positivity)) (by positivity)
 rw [hcc]
 simp only [prod_mul_distrib] at h3
 set u1:=∏ b, ((a b:ℝ)/vb L M b)^(a b)
 set u2:=∏ b, (((vb L M b - a b:ℕ):ℝ)/vb L M b)^(vb L M b - a b)
 set c0:=∏ b, ((vb L M b).choose (a b):ℝ)
 set c1:=∏ b:Fin 3->Fin M, ((vb L M b:ℝ)+1) with hc1
 have hc0':0<=c0:=prod_nonneg fun _ _ => Nat.cast_nonneg _
 have hc1':0<=c1:=prod_nonneg fun _ _ => by positivity
 calc P^2<=P^2 * (c1 * (c0 * u1 * u2)):=le_mul_of_one_le_right (sq_nonneg _) h3
  _ = (c1*c0) * (P * u1 * (P * u2)):=by ring
  _<=(c1*c0) * (m1^A.card * m2^(L^3-A.card)):=mul_le_mul_of_nonneg_left h4 (by positivity)
  _ = _:=by unfold Lam; rw [<-hc1]; ring
theorem upper (hML:M<=L) {t T0 ε:ℝ} (hT:0 < T0) (ht:T0 * (L:ℝ)^2<=t) (hε:0 < ε) (hε1:ε<=1)
  (A:Finset (Xt L)) {m1 m2:ℝ} (hm1:0 < m1) (hm2:0 < m2)
  (hρ1:∀ y, ∑ x∈A, hk (G1 (FSM.tau L)) t x y<=m1) (hρ2:∀ y, ∑ x∈Aᶜ, hk (G1 (FSM.tau L)) t x y<=m2) :
  log (hk (GF (FSM.tau L)) (2*t) A A)<=A.card * log m1 + ((L:ℝ)^3 - A.card) * log m2 +
   2 * (M:ℝ)^3 * log ((L:ℝ)^3+1) + (ε + 70000/(ε^2 * M^2 * T0)) * (L:ℝ)^3:=by
 classical
 have hLp:(0:ℝ) < L:=by exact_mod_cast Nat.pos_of_ne_zero (NeZero.ne L)
 have hMp:(0:ℝ) < M:=by exact_mod_cast Nat.pos_of_ne_zero (NeZero.ne M)
 have ht0:0 < t:=lt_of_lt_of_le (by positivity) ht
 let ψ:Finset (Xt L)->ℝ:=fun C => hk (GF (FSM.tau L)) t A C
 have hψ:∀ C, 0<=ψ C:=fun C => PF_nonneg _ ht0.le A C
 set f:=hk (GF (FSM.tau L)) (2*t) A A with hf
 have hf0:0 < f:=lt_of_lt_of_le (by positivity) (psi_low _ tau_sw t A)
 have hfs:∑ C, ψ C^2 = f:=psi_sq _ tau_sw t A
 let cnt:Finset (Xt L)->(Fin 3->Fin M)->ℕ:=fun C b => (C ∩ Bk L M b).card
 let Y:=(Finset.univ:Finset (Finset (Xt L))).image cnt
 have hcls:∀ a, cls (Bk L M) Finset.univ a = Finset.univ.filter fun C => cnt C = a:=by
  intro a; ext C; rw [cls_mem]; simp only [mem_filter, mem_univ, true_and]
  exact ⟨fun h => funext h, fun h b => congrFun h b⟩
 have hfib:∀ F:Finset (Xt L)->ℝ, ∑ a∈Y, ∑ C∈cls (Bk L M) Finset.univ a, F C = ∑ C, F C:=by
  intro F
  simp only [hcls]
  exact Finset.sum_fiberwise_of_maps_to (fun C _ => Finset.mem_image_of_mem cnt (mem_univ C)) F
 have hA:Y.Nonempty:=Finset.univ_nonempty.image _
 have hVc:Fintype.card (Xt L) = L^3:=by simp [ZMod.card]
 have hvV:∀ b, vb L M b<=L^3:=fun b => (card_le_univ _).trans hVc.le
 have hAc:(Y.card:ℝ)<=((L:ℝ)^3+1)^(M^3):=by
  have h1:Y ⊆ Fintype.piFinset fun _:Fin 3->Fin M => Finset.range (L^3+1):=by
   intro a ha
   obtain ⟨C, _, rfl⟩:=mem_image.mp ha
   exact Fintype.mem_piFinset.mpr fun b => mem_range.mpr (Nat.lt_succ_of_le
    ((card_le_card inter_subset_right).trans (hvV b)))
  have h2:=card_le_card h1
  rw [Fintype.card_piFinset] at h2
  simp only [card_range, prod_const, card_univ, Fintype.card_fun, Fintype.card_fin] at h2
  exact_mod_cast h2
 set w:=L/M with hw
 have hw1:1<=w:=(Nat.one_le_div_iff (Nat.pos_of_ne_zero (NeZero.ne M))).mpr hML
 have hwp:(1:ℝ)<=w:=by exact_mod_cast hw1
 have hwL:(w:ℝ)<=L/M:=Nat.cast_div_le
 set E:=En (Finset.univ:Finset (Finset (Xt L))) ψ with hE
 have hE0:0<=E:=En_nonneg _ _
 have hEb:E<=2 * (L:ℝ)^3/t * f:=by
  have:=psi_energy (FSM.tau L) tau_sw ht0 A
  rw [hVc] at this; push_cast at this; exact this
 have hns:=near_sum (Finset.univ:Finset (Finset (Xt L))) (fun _ _ _ => mem_univ _) ψ w
 have hD:∑ b, Db (Bk L M) Finset.univ ψ b<=(2*(w:ℝ)+1)^3 * (36*(w:ℝ)^2 * E):=by
  refine le_trans ?_ hns
  unfold Db
  rw [sum_comm]
  have e1:∑ x:Xt L, ∑ y:Xt L, (if near w x y then ∑ C, (ψ C - ψ (C.image (Equiv.swap x y)))^2 else 0) =
    ∑ C, ∑ x:Xt L, ∑ y:Xt L, if near w x y then (ψ C - ψ (C.image (Equiv.swap x y)))^2 else 0:=by
   rw [sum_comm (s:=Finset.univ (α:=Finset (Xt L)))]
   refine sum_congr rfl fun x _ => ?_
   rw [sum_comm (s:=Finset.univ (α:=Finset (Xt L)))]
   refine sum_congr rfl fun y _ => ?_
   split_ifs <;> simp
  rw [e1]
  refine sum_le_sum fun C _ => ?_
  have e2:∀ b, ∑ x∈C ∩ Bk L M b, ∑ y∈Bk L M b \ C, (ψ C - ψ (insert y (C.erase x)))^2 <=
    ∑ x∈Finset.univ.filter (fun x:Xt L => bi L M x = b), ∑ y:Xt L,
     if near w x y then (ψ C - ψ (C.image (Equiv.swap x y)))^2 else 0:=by
   intro b
   have hn:∀ x y:Xt L, 0<=if near w x y then (ψ C - ψ (C.image (Equiv.swap x y)))^2 else 0:=by
    intro x y; split_ifs <;> positivity
   refine le_trans (sum_le_sum fun x hx => ?_) (sum_le_sum_of_subset_of_nonneg
    (show C ∩ Bk L M b ⊆ _ from inter_subset_right) fun x _ _ => sum_nonneg fun y _ => hn x y)
   refine le_trans (le_of_eq (sum_congr rfl fun y hy => ?_)) (sum_le_sum_of_subset_of_nonneg
    (subset_univ (Bk L M b \ C)) fun y _ _ => hn x y)
   obtain ⟨hx1, hx2⟩:=mem_inter.mp hx
   obtain ⟨hy1, hy2⟩:=mem_sdiff.mp hy
   rw [ite_eq_left (Bk_near L M b x y hx2 hy1), swap_im C hx1 hy2]
  refine (sum_le_sum fun b _ => e2 b).trans (le_of_eq ?_)
  exact Finset.sum_fiberwise (g:=bi L M) _ _
 have hup:∑ a∈Y, ent (cls (Bk L M) Finset.univ a) (fun C => ψ C^2) <=
   (ε + 70000/(ε^2 * M^2 * T0)) * (L:ℝ)^3 * f:=by
  have h1:=sum_le_sum fun a (_:a∈Y) => block_ent hε hε1 (Bk L M) (Bk_disj L M) Finset.univ a ψ
  refine h1.trans ?_
  rw [sum_comm]
  have h2:∀ b∈(Finset.univ:Finset (Fin 3->Fin M)), ∑ a∈Y, (ε * (Bk L M b).card * ∑ C∈cls (Bk L M) Finset.univ a, ψ C^2 +
    (36/ε^2)/(Bk L M b).card * Db (Bk L M) (cls (Bk L M) Finset.univ a) ψ b) <=
    ε * f * (Bk L M b).card + (36/ε^2)/(w:ℝ)^3 * Db (Bk L M) Finset.univ ψ b:=by
   intro b _
   rw [sum_add_distrib, <-mul_sum, <-mul_sum, hfib, hfs]
   have h3:∑ a∈Y, Db (Bk L M) (cls (Bk L M) Finset.univ a) ψ b = Db (Bk L M) Finset.univ ψ b:=hfib _
   rw [h3]
   have h4:(w:ℝ)^3<=(Bk L M b).card:=by exact_mod_cast Bk_card L M b
   have h5:0<=Db (Bk L M) Finset.univ ψ b:=sum_nonneg fun _ _ => sum_nonneg fun _ _ =>
    sum_nonneg fun _ _ => sq_nonneg _
   refine add_le_add (le_of_eq (by ring)) (mul_le_mul_of_nonneg_right ?_ h5)
   exact div_le_div_of_nonneg_left (by positivity) (by positivity) h4
  refine (sum_le_sum h2).trans ?_
  rw [sum_add_distrib, <-mul_sum, <-mul_sum]
  have h3:∑ b, ((Bk L M b).card:ℝ) = (L:ℝ)^3:=by
   have:=sum_card M (Finset.univ:Finset (Xt L))
   simp only [Finset.univ_inter, card_univ, hVc] at this
   exact_mod_cast this
  rw [h3]
  have h4:(2*(w:ℝ)+1)^3<=27*(w:ℝ)^3:=by
   have:=pow_le_pow_left₀ (by positivity) (show 2*(w:ℝ)+1<=3*w by linarith) 3
   calc _<=_:=this
    _ = _:=by ring
  have h5:(36/ε^2)/(w:ℝ)^3 * ∑ b, Db (Bk L M) Finset.univ ψ b<=(70000/(ε^2 * M^2 * T0)) * (L:ℝ)^3 * f:=by
   calc _<=(36/ε^2)/(w:ℝ)^3 * (27*(w:ℝ)^3 * (36*(w:ℝ)^2 * E)):=by
         refine mul_le_mul_of_nonneg_left (hD.trans ?_) (by positivity)
         exact mul_le_mul_of_nonneg_right h4 (by positivity)
    _ = (34992/ε^2) * ((w:ℝ)^2 * E):=by field_simp; ring
    _<=(34992/ε^2) * ((L/M:ℝ)^2 * (2 * (L:ℝ)^3/(T0*(L:ℝ)^2) * f)):=by
     refine mul_le_mul_of_nonneg_left ?_ (by positivity)
     refine mul_le_mul (pow_le_pow_left₀ (by positivity) hwL 2) (hEb.trans ?_) hE0 (by positivity)
     exact mul_le_mul_of_nonneg_right (div_le_div_of_nonneg_left (by positivity) (by positivity) ht) hf0.le
    _ = (69984/(ε^2 * M^2 * T0)) * (L:ℝ)^3 * f:=by field_simp; ring
    _<=_:=by
     refine mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right ?_ (by positivity)) hf0.le
     exact div_le_div_of_nonneg_right (by norm_num) (by positivity)
  have e:(ε + 70000/(ε^2 * M^2 * T0)) * (L:ℝ)^3 * f = ε * f * (L:ℝ)^3 + (70000/(ε^2 * M^2 * T0)) * (L:ℝ)^3 * f:=by ring
  rw [e]; linarith
 set Λ:=Lam L M m1 m2 A.card with hΛd
 have hΛ:0 < Λ:=by rw [hΛd]; unfold Lam; positivity
 have hlo:f * (log f - log Y.card) - f * log Λ<=∑ a∈Y, ent (cls (Bk L M) Finset.univ a) (fun C => ψ C^2):=by
  have h1:=sum_le_sum fun a (_:a∈Y) => ent_low (cls (Bk L M) Finset.univ a) ψ hψ hΛ
   (cls_sq M ht0.le A a hm1 hm2 hρ1 hρ2)
  refine le_trans ?_ h1
  have h2:=ent_split Y hA (fun a => ∑ C∈cls (Bk L M) Finset.univ a, ψ C^2)
   (fun a => sum_nonneg fun _ _ => sq_nonneg _) (by rw [hfib, hfs]; exact hf0)
  rw [hfib, hfs] at h2
  rw [sum_sub_distrib, <-sum_mul, hfib, hfs]
  linarith
 have hmain:log f<=log Y.card + log Λ + (ε + 70000/(ε^2 * M^2 * T0)) * (L:ℝ)^3:=by
  have:=hlo.trans hup
  by_contra h
  push Not at h
  have:=mul_lt_mul_of_pos_left h hf0
  linarith
 have hl1:log Y.card<=(M:ℝ)^3 * log ((L:ℝ)^3+1):=by
  have:=log_le_log (by exact_mod_cast hA.card_pos) hAc
  rw [log_pow] at this; push_cast at this; exact this
 have hcA:A.card<=L^3:=(card_le_univ _).trans hVc.le
 have hl2:log Λ<=A.card * log m1 + ((L:ℝ)^3 - A.card) * log m2 + (M:ℝ)^3 * log ((L:ℝ)^3+1):=by
  have hpr:(0:ℝ) < ∏ b:Fin 3->Fin M, ((vb L M b:ℝ)+1):=Finset.prod_pos fun _ _ => by positivity
  rw [hΛd]; unfold Lam
  rw [log_mul (by positivity) hpr.ne', log_mul (by positivity) (by positivity), log_pow, log_pow,
   Nat.cast_sub hcA]
  have h1:∏ b:Fin 3->Fin M, ((vb L M b:ℝ)+1)<=((L:ℝ)^3+1)^(M^3):=by
   calc _<=∏ _b:Fin 3->Fin M, ((L:ℝ)^3+1):=prod_le_prod₀ (fun _ _ => by positivity) fun b _ => by
         have:(vb L M b:ℝ)<=(L:ℝ)^3:=by exact_mod_cast hvV b
         linarith
    _ = _:=by simp
  have h2:=log_le_log hpr h1
  rw [log_pow] at h2; push_cast at h2 ⊢; linarith
 linarith
end up
end FME
end
section
namespace FME
open Finset (sum_mul sum_le_sum single_le_sum sum_nonneg sum_comm sum_eq_zero_iff_of_nonneg sum_eq_zero sum_sub_distrib sum_div mul_sum sum_congr sum_add_distrib sum_product card_product mem_sigma mem_powersetCard card_erase_of_mem notMem_erase mem_insert_self insert_erase erase_insert mem_sdiff sum_image disjoint_left mem_image sum_const mem_erase mem_insert card_powersetCard card_eq_zero mem_range mem_product mem_filter mem_powerset empty_union union_empty inter_subset_right mem_union mem_inter induction_on prod_insert mem_univ card_univ prod_const mem_Icc subset_univ sum_le_sum_of_subset_of_nonneg sum_neg_distrib sum_pos card_range mem_coe card_le_card prod_congr prod_nonneg prod_le_prod₀ prod_mul_distrib card_le_univ)
open Real (log log_le_sub_one_of_pos log_div log_le_log log_mul log_pow exp exp_zero exp_pos rpow_pos_of_pos mul_rpow rpow_natCast rpow_mul log_rpow norm_eq_abs dist_eq)
open Matrix FDD Filter Topology
section four
variable (L:ℕ) [NeZero L]
lemma ch_neg (k:ZMod L):ch L (-k) = ch L k:=by
 unfold ch
 rw [AddChar.map_neg_eq_conj, Complex.conj_re]
lemma cgC (t:ℝ) (a b:ZMod L):((hk (cg L) t a b:ℝ):ℂ) =
  (1/(L:ℂ)) * ∑ k:ZMod L, ((exp (-t*(1-ch L k)):ℝ):ℂ) * ZMod.stdAddChar (k*(a-b)):=by
 set S:ℂ:=∑ k:ZMod L, ((exp (-t*(1-ch L k)):ℝ):ℂ) * ZMod.stdAddChar (k*(a-b)) with hS
 have h1:(starRingEnd ℂ) S = S:=by
  rw [hS, map_sum, <-Equiv.sum_comp (Equiv.neg (ZMod L))]
  refine sum_congr rfl fun k _ => ?_
  rw [map_mul, Complex.conj_ofReal, Equiv.neg_apply, ch_neg, show -k*(a-b) = -(k*(a-b)) by ring, AddChar.map_neg_eq_conj, Complex.conj_conj]
 have h2:S.re = ∑ k, exp (-t * (1 - ch L k)) * ch L (k*(a-b)):=by
  rw [hS, Complex.re_sum]
  exact sum_congr rfl fun k _ => by rw [Complex.re_ofReal_mul]; rfl
 rw [cg_kernel, <-h2, <-Complex.conj_eq_iff_re.mp h1]
 push_cast; simp
noncomputable def wk (t:ℝ) (k:Fin 3->ZMod L):ℝ:=∏ d, exp (-t*(1-ch L (k d)))
lemma prod_exp3 {κ:Type} [Fintype κ] [DecidableEq κ] (c:ℂ) (F:Fin 3->κ->ℂ) :
  ∏ d, (c * ∑ k, F d k) = c^3 * ∑ k:Fin 3->κ, ∏ d, F d (k d):=by
 rw [prod_mul_distrib, prod_const, card_univ, Fintype.card_fin, Finset.prod_univ_sum, Fintype.piFinset_univ]
noncomputable def Ah (A:Finset (Xt L)) (k:Fin 3->ZMod L):ℂ:=∑ x∈A, ∏ d, ZMod.stdAddChar (k d * x d)
lemma rhoC (hL:3<=L) (t:ℝ) (A:Finset (Xt L)) (y:Xt L) :
  ((∑ x∈A, hk (G1 (FSM.tau L)) t x y:ℝ):ℂ) =
   (1/(L:ℂ))^3 * ∑ k:Fin 3->ZMod L, (wk L t k:ℂ) * (∏ d, ZMod.stdAddChar (-(k d * y d)):ℂ) * Ah L A k:=by
 have h1:∀ x:Xt L, ((hk (G1 (FSM.tau L)) t x y:ℝ):ℂ) =
   (1/(L:ℂ))^3 * ∑ k:Fin 3->ZMod L, (wk L t k:ℂ) * (∏ d, ZMod.stdAddChar (-(k d * y d)):ℂ) * ∏ d, (ZMod.stdAddChar (k d * x d):ℂ):=by
  intro x
  rw [G1_kernel L hL, Complex.ofReal_prod, prod_congr rfl fun d _ => cgC L t (x d) (y d)]
  rw [prod_exp3 (1/(L:ℂ)) (fun d k => ((exp (-t*(1-ch L k)):ℝ):ℂ) * ZMod.stdAddChar (k*(x d-y d)))]
  refine congrArg (fun z => (1/(L:ℂ))^3 * z) (sum_congr rfl fun k _ => ?_)
  have e:(wk L t k:ℂ) = ∏ d, ((exp (-t*(1-ch L (k d))):ℝ):ℂ):=Complex.ofReal_prod _ _
  rw [e, <-prod_mul_distrib, <-prod_mul_distrib]
  refine prod_congr rfl fun d _ => ?_
  rw [mul_assoc, <-AddChar.map_add_eq_mul, show k d * (x d - y d) = -(k d * y d) + k d * x d by ring]
 rw [Complex.ofReal_sum, sum_congr rfl fun x _ => h1 x, <-mul_sum, sum_comm]
 congr 1
 refine sum_congr rfl fun k _ => ?_
 rw [<-mul_sum]; rfl
lemma wk_nonneg (t:ℝ) (k:Fin 3->ZMod L):0<=wk L t k:=prod_nonneg fun _ _ => (exp_pos _).le
lemma rho_bd (hL:3<=L) (t:ℝ) (A:Finset (Xt L)) (y:Xt L) :
  |∑ x∈A, hk (G1 (FSM.tau L)) t x y - A.card/(L:ℝ)^3| <=
   ∑ k:Fin 3->ZMod L, if k = 0 then 0 else wk L t k * (‖Ah L A k‖/(L:ℝ)^3):=by
 classical
 have h:=rhoC L hL t A y
 rw [<-Finset.add_sum_erase _ _ (mem_univ (0:Fin 3->ZMod L))] at h
 have h0:(wk L t 0:ℂ) * (∏ d, ZMod.stdAddChar (-((0:Fin 3->ZMod L) d * y d)):ℂ) * Ah L A 0 = A.card:=by
  simp [wk, Ah, ch_zero]
 rw [h0] at h
 have e:((∑ x∈A, hk (G1 (FSM.tau L)) t x y - A.card/(L:ℝ)^3:ℝ):ℂ) = (1/(L:ℂ))^3 *
   ∑ k∈Finset.univ.erase (0:Fin 3->ZMod L), (wk L t k:ℂ) * (∏ d, ZMod.stdAddChar (-(k d * y d)):ℂ) * Ah L A k:=by
  rw [Complex.ofReal_sub, h]; push_cast; ring
 rw [<-norm_eq_abs, <-Complex.norm_real, e, norm_mul]
 have h1:‖(1/(L:ℂ))^3‖ = 1/(L:ℝ)^3:=by rw [norm_pow, norm_div, norm_one, Complex.norm_natCast]; ring
 rw [h1]
 refine (mul_le_mul_of_nonneg_left (norm_sum_le _ _) (by positivity)).trans ?_
 rw [mul_sum, <-Finset.add_sum_erase _ (fun k:Fin 3->ZMod L => if k = 0 then 0 else wk L t k * (‖Ah L A k‖/(L:ℝ)^3))
  (mem_univ (0:Fin 3->ZMod L)), ite_eq_left rfl, zero_add]
 refine sum_le_sum fun k hk => le_of_eq ?_
 rw [ite_eq_right (Finset.ne_of_mem_erase hk), norm_mul, norm_mul, Complex.norm_real, norm_eq_abs, abs_of_nonneg (wk_nonneg L t k),
  norm_prod, prod_congr rfl fun d _ => AddChar.norm_apply _ _]
 simp only [Finset.prod_const_one]; ring
noncomputable def Fh (A:Finset (Xt L)) (k:Fin 3->ℤ):ℂ:=
 ∑ x∈A, Complex.exp (Complex.I*((2*Real.pi*(∑ i, (k i:ℝ)*(x i).val)/(L:ℝ):ℝ):ℂ))
lemma Ah_eq (A:Finset (Xt L)) (k:Fin 3->ZMod L):Ah L A k = Fh L A fun d => (k d).valMinAbs:=by
 unfold Ah Fh
 refine sum_congr rfl fun x _ => ?_
 have:∀ d, (ZMod.stdAddChar (k d * x d):ℂ) = Complex.exp (2*Real.pi*Complex.I*(((k d).valMinAbs * ((x d).val:ℤ):ℤ):ℂ)/L):=by
  intro d
  rw [<-ZMod.stdAddChar_coe]
  congr 1; push_cast
  rw [ZMod.natCast_zmod_val]
 rw [prod_congr rfl fun d _ => this d, <-Complex.exp_sum]
 congr 1
 push_cast
 rw [mul_sum, sum_div, mul_sum]
 exact sum_congr rfl fun d _ => by ring
lemma exp_bd {τ:ℝ} (hτ:0 < τ) (k:ZMod L) :
  exp (-(τ*(L:ℝ)^2)*(1-ch L k))<=exp (-(8*τ) * ((k.valMinAbs:ℤ):ℝ)^2):=by
 have hL:(0:ℝ) < L:=by exact_mod_cast Nat.pos_of_ne_zero (NeZero.ne L)
 have hpi:=Real.pi_pos
 set m:=k.valMinAbs with hm
 have e:ch L k = Real.cos (2*Real.pi*m/L):=by rw [<-ch_int, hm, ZMod.coe_valMinAbs]
 have hI:=ZMod.valMinAbs_mem_Ioc k
 have hmR:|(m:ℝ)| * 2<=L:=by
  have:|m| * 2<=(L:ℤ):=by
   have h1:=hI.1; have h2:=hI.2
   rcases abs_cases m with ⟨h, _⟩ | ⟨h, _⟩ <;> omega
  exact_mod_cast this
 have hb:|2*Real.pi*m/(L:ℝ)|<=Real.pi:=by
  rw [abs_div, abs_mul, abs_of_pos (by positivity:0 < 2*Real.pi), abs_of_pos hL, div_le_iff₀ hL]; nlinarith
 have h2:=Real.cos_le_one_sub_mul_cos_sq hb
 have e2:2/Real.pi^2*(2*Real.pi*m/(L:ℝ))^2 = 8*(m:ℝ)^2/(L:ℝ)^2:=by field_simp; ring
 rw [e2] at h2
 rw [e]
 refine Real.exp_le_exp.mpr ?_
 have h3:8*(m:ℝ)^2/(L:ℝ)^2<=1 - Real.cos (2*Real.pi*m/L):=by linarith
 have h4:=mul_le_mul_of_nonneg_left h3 (by positivity:0<=τ*(L:ℝ)^2)
 have h5:τ*(L:ℝ)^2*(8*(m:ℝ)^2/(L:ℝ)^2) = 8*τ*(m:ℝ)^2:=by field_simp
 linarith
noncomputable def gs (τ:ℝ) (k:Fin 3->ℤ):ℝ:=∏ d, exp (-(8*τ) * (k d:ℝ)^2)
lemma gs_sum {τ:ℝ} (hτ:0 < τ):Summable (gs τ):=
 (pi_hasSum (I:=Fin 3) (fun _ (m:ℤ) => exp (-(8*τ) * (m:ℝ)^2)) (fun _ => _)
  (fun _ _ => (exp_pos _).le) (fun _ => (gauss_summable (by positivity)).hasSum)).summable
lemma gs_nonneg (τ:ℝ) (k:Fin 3->ℤ):0<=gs τ k:=prod_nonneg fun _ _ => (exp_pos _).le
lemma Fh_le (A:Finset (Xt L)) (k:Fin 3->ℤ):‖Fh L A k‖/(L:ℝ)^3<=1:=by
 have hL:(0:ℝ) < L:=by exact_mod_cast Nat.pos_of_ne_zero (NeZero.ne L)
 rw [div_le_one (by positivity)]
 refine (norm_sum_le _ _).trans ?_
 have:∀ x∈A, ‖Complex.exp (Complex.I*((2*Real.pi*(∑ i, (k i:ℝ)*(x i).val)/(L:ℝ):ℝ):ℂ))‖ = 1:=by
  intro x _; rw [mul_comm, Complex.norm_exp_ofReal_mul_I]
 rw [sum_congr rfl this, sum_const, nsmul_eq_mul, mul_one]
 have h:=card_le_univ A
 have h2:Fintype.card (Xt L) = L^3:=by simp [ZMod.card]
 rw [h2] at h; exact_mod_cast h
noncomputable def Gk (τ:ℝ) (A:Finset (Xt L)) (k:Fin 3->ℤ):ℝ:=if k = 0 then 0 else gs τ k * (‖Fh L A k‖/(L:ℝ)^3)
lemma Gk_nonneg (τ:ℝ) (A:Finset (Xt L)) (k:Fin 3->ℤ):0<=Gk L τ A k:=by
 unfold Gk; split_ifs
 . exact le_rfl
 . exact mul_nonneg (gs_nonneg τ k) (by positivity)
lemma Gk_le (τ:ℝ) (A:Finset (Xt L)) (k:Fin 3->ℤ):Gk L τ A k<=gs τ k:=by
 unfold Gk; split_ifs
 . exact gs_nonneg τ k
 . exact mul_le_of_le_one_right (gs_nonneg τ k) (Fh_le L A k)
lemma rho_ts (hL:3<=L) {τ:ℝ} (hτ:0 < τ) (A:Finset (Xt L)) (y:Xt L) :
  |∑ x∈A, hk (G1 (FSM.tau L)) (τ*(L:ℝ)^2) x y - A.card/(L:ℝ)^3|<=∑' k, Gk L τ A k:=by
 classical
 refine (rho_bd L hL _ A y).trans ?_
 let ι:(Fin 3->ZMod L)->(Fin 3->ℤ):=fun k d => (k d).valMinAbs
 have hι:Function.Injective ι:=fun a b h => funext fun d => ZMod.injective_valMinAbs (congrFun h d)
 have hs:Summable (Gk L τ A):=(gs_sum hτ).of_nonneg_of_le (Gk_nonneg L τ A) (Gk_le L τ A)
 refine le_trans ?_ (hs.sum_le_tsum (Finset.univ.image ι) fun k _ => Gk_nonneg L τ A k)
 rw [sum_image fun a _ b _ h => hι h]
 refine sum_le_sum fun k _ => ?_
 have h0:ι k = 0 ↔ k = 0:=by
  constructor
  . intro h; refine hι (h.trans ?_); funext d; simp [ι]
  . rintro rfl; funext d; simp [ι]
 unfold Gk
 by_cases hk:k = 0
 . rw [ite_eq_left hk, ite_eq_left (h0.mpr hk)]
 . rw [ite_eq_right hk, ite_eq_right fun h => hk (h0.mp h), Ah_eq]
   refine mul_le_mul_of_nonneg_right ?_ (by positivity)
   exact prod_le_prod₀ (fun d _ => (exp_pos _).le) fun d _ => exp_bd L hτ (k d)
lemma G1_col (t:ℝ) (y:Xt L):∑ x, hk (G1 (FSM.tau L)) t x y = 1:=by
 have h:(G1 (FSM.tau L))ᵀ = G1 (FSM.tau L):=gen_transpose _ (g1_inv _ tau_sw)
 rw [sum_congr rfl fun x _ => hk_symm _ h t x y]
 exact hk_row _ (gen_row _) t y
end four
theorem unif (A:∀ l:ℕ, Finset (Xt (l+3))) {m τ:ℝ} (hτ:0 < τ)
  (h0:Tendsto (fun l => ((A l).card:ℝ)/((l+3:ℕ):ℝ)^3) atTop (𝓝 m))
  (hw:∀ k:Fin 3->ℤ, k ≠ 0->Tendsto (fun l => ‖Fh (l+3) (A l) k‖/((l+3:ℕ):ℝ)^3) atTop (𝓝 0)) {ε:ℝ} (hε:0 < ε) :
  ∀ᶠ l in atTop, ∀ y, |∑ x∈A l, hk (G1 (FSM.tau (l+3))) (τ*((l+3:ℕ):ℝ)^2) x y - m|<=ε:=by
 have h1:Tendsto (fun l => ∑' k, Gk (l+3) τ (A l) k) atTop (𝓝 (∑' _k:Fin 3->ℤ, (0:ℝ))):=by
  refine tendsto_tsum_of_dominated_convergence (bound:=gs τ) (gs_sum hτ) ?_ ?_
  . intro k
    by_cases hk:k = 0
    . simp only [Gk, ite_eq_left hk]; exact tendsto_const_nhds
    . simp only [Gk, ite_eq_right hk]
      have:=(hw k hk).const_mul (gs τ k)
      rwa [mul_zero] at this
  . refine Eventually.of_forall fun l k => ?_
    rw [norm_eq_abs, abs_of_nonneg (Gk_nonneg _ _ _ _)]
    exact Gk_le _ _ _ _
 rw [tsum_zero] at h1
 have h2:=h1.eventually (gt_mem_nhds (show 0 < ε/2 by positivity))
 have h3:=(Metric.tendsto_nhds.mp h0) (ε/2) (by positivity)
 filter_upwards [h2, h3] with l a b y
 have c:=rho_ts (l+3) (by omega) hτ (A l) y
 rw [dist_eq] at b
 have:=abs_sub_le (∑ x∈A l, hk (G1 (FSM.tau (l+3))) (τ*((l+3:ℕ):ℝ)^2) x y) ((A l).card/((l+3:ℕ):ℝ)^3) m
 linarith
noncomputable def H2 (x:ℝ):ℝ:=x * log x + (1-x) * log (1-x)
theorem asym (A:∀ l:ℕ, Finset (Xt (l+3))) {m τ:ℝ} (hm0:0 < m) (hm1:m < 1) (hτ:0 < τ)
  (h0:Tendsto (fun l => ((A l).card:ℝ)/((l+3:ℕ):ℝ)^3) atTop (𝓝 m))
  (hw:∀ k:Fin 3->ℤ, k ≠ 0->Tendsto (fun l => ‖Fh (l+3) (A l) k‖/((l+3:ℕ):ℝ)^3) atTop (𝓝 0)) {η:ℝ} (hη:0 < η) :
  ∀ᶠ l in atTop, log (hk (GF (FSM.tau (l+3))) (2*(τ*((l+3:ℕ):ℝ)^2)) (A l) (A l))<=(H2 m + η) * ((l+3:ℕ):ℝ)^3:=by
 obtain ⟨ε, hε, hε1, hε2⟩:∃ ε:ℝ, 0 < ε ∧ ε<=1 ∧ ε<=η/8:=⟨min 1 (η/8), by positivity, min_le_left _ _, min_le_right _ _⟩
 obtain ⟨M, hM⟩:=exists_nat_gt (70000/(ε^2*τ)/(η/8) + 1)
 have hM1:(1:ℝ) < M:=lt_of_le_of_lt (by linarith [show 0<=70000/(ε^2*τ)/(η/8) by positivity]) hM
 have hMp:0 < M:=by exact_mod_cast (zero_lt_one.trans hM1)
 have:NeZero M:=⟨hMp.ne'⟩
 have hM2:70000/(ε^2*(M:ℝ)^2*τ)<=η/8:=by
  have h1:70000/(ε^2*τ)/(η/8)<=(M:ℝ)^2:=by nlinarith
  rw [div_le_iff₀ (by positivity)] at h1
  have h2:70000/(ε^2*(M:ℝ)^2*τ) = 70000/(ε^2*τ)/(M:ℝ)^2:=by field_simp
  rw [h2, div_le_iff₀ (by positivity)]; linarith
 have hc:Tendsto (fun d:ℝ => m * log (m+d) + (1-m) * log (1-m+d)) (𝓝[>] 0) (𝓝 (H2 m)):=by
  have h1:ContinuousAt (fun d:ℝ => m * log (m+d) + (1-m) * log (1-m+d)) 0:=by
   refine ContinuousAt.add (ContinuousAt.mul continuousAt_const (ContinuousAt.log (by fun_prop) ?_))
    (ContinuousAt.mul continuousAt_const (ContinuousAt.log (by fun_prop) ?_))
   . simpa using hm0.ne'
   . simpa using (sub_pos.mpr hm1).ne'
  have h2:=h1.tendsto
  have h3:m * log (m+0) + (1-m) * log (1-m+0) = H2 m:=by simp [H2]
  rw [h3] at h2
  exact h2.mono_left nhdsWithin_le_nhds
 obtain ⟨δ, hδ1, hδ0⟩:=((hc.eventually (gt_mem_nhds (show H2 m < H2 m + η/8 by linarith))).and self_mem_nhdsWithin).exists
 have hδ0:0 < δ:=hδ0
 have hu:=unif A hτ h0 hw hδ0
 have hl1:Tendsto (fun l => ((A l).card:ℝ)/((l+3:ℕ):ℝ)^3 * log (m+δ) + (1 - ((A l).card:ℝ)/((l+3:ℕ):ℝ)^3) * log (1-m+δ)) atTop
   (𝓝 (m * log (m+δ) + (1-m) * log (1-m+δ))):=
  (h0.mul_const _).add ((tendsto_const_nhds.sub h0).mul_const _)
 have hV:Tendsto (fun l:ℕ => ((l+3:ℕ):ℝ)^3 + 1) atTop atTop:=by
  refine tendsto_atTop_mono (fun l => ?_) tendsto_natCast_atTop_atTop
  push_cast
  have:(0:ℝ)<=l:=Nat.cast_nonneg l
  nlinarith [pow_nonneg this 2, pow_nonneg this 3]
 have hl2:Tendsto (fun l:ℕ => 4 * (M:ℝ)^3 * (log (((l+3:ℕ):ℝ)^3 + 1) / (((l+3:ℕ):ℝ)^3 + 1))) atTop (𝓝 0):=by
  have h1:Tendsto (fun x:ℝ => log x / x) atTop (𝓝 0):=by
   simpa using Real.isLittleO_log_id_atTop.tendsto_div_nhds_zero
  have:=(h1.comp hV).const_mul (4 * (M:ℝ)^3)
  rwa [mul_zero] at this
 filter_upwards [hu, hl1.eventually (gt_mem_nhds (show _ < H2 m + η/4 by linarith)), hl2.eventually (gt_mem_nhds (show (0:ℝ) < η/8 by positivity)),
  eventually_ge_atTop M] with l a b c d
 have hLp:(0:ℝ) < ((l+3:ℕ):ℝ):=by positivity
 have hVp:(0:ℝ) < ((l+3:ℕ):ℝ)^3:=by positivity
 have hV1:(1:ℝ)<=((l+3:ℕ):ℝ)^3:=one_le_pow₀ (by push_cast; linarith [(Nat.cast_nonneg l:(0:ℝ)<=l)])
 have key:=upper (L:=l+3) M (by omega) (t:=τ*((l+3:ℕ):ℝ)^2) (T0:=τ) hτ le_rfl hε hε1 (A l) (m1:=m+δ) (m2:=1-m+δ)
  (by linarith) (by linarith) (fun y => by have:=(abs_le.mp (a y)).2; linarith) (fun y => by
   have h1:=(abs_le.mp (a y)).1
   have h2:=Finset.sum_add_sum_compl (A l) fun x => hk (G1 (FSM.tau (l+3))) (τ*((l+3:ℕ):ℝ)^2) x y
   rw [G1_col] at h2; linarith)
 refine key.trans ?_
 set V:=((l+3:ℕ):ℝ)^3 with hVd
 have e1:((A l).card:ℝ) * log (m+δ) + (V - (A l).card) * log (1-m+δ) =
  (((A l).card:ℝ)/V * log (m+δ) + (1 - ((A l).card:ℝ)/V) * log (1-m+δ)) * V:=by field_simp
 have e2:2 * (M:ℝ)^3 * log (V+1)<=η/8 * V:=by
  have hlg:0<=log (V+1):=Real.log_nonneg (by linarith)
  have h1:4 * (M:ℝ)^3 * (log (V+1)/(V+1)) * (V+1) = 4 * (M:ℝ)^3 * log (V+1):=by field_simp
  have h2:=mul_le_mul_of_nonneg_right c.le (show 0<=V+1 by linarith)
  rw [h1] at h2
  have h3:η/8*(V+1)<=η/8*(2*V):=mul_le_mul_of_nonneg_left (by linarith) (by positivity)
  linarith
 have e3:(ε + 70000/(ε^2*(M:ℝ)^2*τ)) * V<=(η/4) * V:=mul_le_mul_of_nonneg_right (by linarith) hVp.le
 have e4:=mul_le_mul_of_nonneg_right b.le hVp.le
 rw [e1]
 have:(H2 m + η) * V = (H2 m + η/4)*V + η/8*V + η/4*V + (3*η/8)*V:=by ring
 have:0<=(3*η/8)*V:=by positivity
 linarith
end FME
end
section
namespace FME
open Finset (sum_mul sum_le_sum single_le_sum sum_nonneg sum_comm sum_eq_zero_iff_of_nonneg sum_eq_zero sum_sub_distrib sum_div mul_sum sum_congr sum_add_distrib sum_product card_product mem_sigma mem_powersetCard card_erase_of_mem notMem_erase mem_insert_self insert_erase erase_insert mem_sdiff sum_image disjoint_left mem_image sum_const mem_erase mem_insert card_powersetCard card_eq_zero mem_range mem_product mem_filter mem_powerset empty_union union_empty inter_subset_right mem_union mem_inter induction_on prod_insert mem_univ card_univ prod_const mem_Icc subset_univ sum_le_sum_of_subset_of_nonneg sum_neg_distrib sum_pos card_range mem_coe card_le_card prod_congr prod_nonneg prod_le_prod₀ prod_mul_distrib card_le_univ)
open Real (log log_le_sub_one_of_pos log_div log_le_log log_mul log_pow exp exp_zero exp_pos rpow_pos_of_pos mul_rpow rpow_natCast rpow_mul log_rpow norm_eq_abs dist_eq)
open Matrix FDD Filter Topology
lemma tang {x W q:ℝ} (hx:0<=x) (hW:0 < W) (hq:0 < q) (hq1:q<=1) :
  W^(q-1) * (x - (1-q)*(x^2/W - x))<=x^q:=by
 rcases hx.eq_or_lt with h | h
 . rw [<-h, Real.zero_rpow hq.ne']; simp
 have h1:=log_le_sub_one_of_pos (show 0 < x/W by positivity)
 have h2:=Real.add_one_le_exp ((q-1) * log (x/W))
 rw [mul_comm (q-1), <-Real.rpow_def_of_pos (by positivity), Real.div_rpow h.le hW.le] at h2
 have h3:1 - (1-q)*(x/W - 1)<=x^(q-1)/W^(q-1):=by nlinarith
 rw [le_div_iff₀ (by positivity)] at h3
 have h4:=mul_le_mul_of_nonneg_left h3 h.le
 have h5:x * x^(q-1) = x^q:=by
  conv_lhs => rw [show x * x^(q-1) = x^(1:ℝ) * x^(q-1) by rw [Real.rpow_one], <-Real.rpow_add h]
  congr 1; ring
 rw [h5] at h4
 refine le_trans (le_of_eq ?_) h4
 field_simp
section low
variable {X I:Type} [Fintype X] [DecidableEq X] [Fintype I]
variable (τ:I->Equiv.Perm X) (hτ:∀ i, ∃ a b, τ i = Equiv.swap a b)
lemma slice_sum (t:ℝ) (A:Finset X) (F:Finset X->ℝ) (hF:∀ C, C.card ≠ A.card->F C = 0) :
  ∑ C∈Finset.univ.powersetCard A.card, F C = ∑ C, F C:=by
 refine Finset.sum_subset (subset_univ _) fun C _ hC => hF C fun h => hC ?_
 exact mem_powersetCard.mpr ⟨subset_univ _, h⟩
include hτ in
lemma one_side {K:ℝ} (A:Finset X) (hK:∀ φ:Finset X->ℝ, ent (Finset.univ.powersetCard A.card) (fun C => φ C^2) <=
   K * ∑ C∈Finset.univ.powersetCard A.card, ∑ i, (φ C - φ (C.image (τ i)))^2) (hK0:0<=K)
  {q u δ:ℝ} (hq0:0 < q) (hq:q<=1/2) (hu:0 < u) (hqu:4*K*q<=u) (hδ:0 < δ) :
  -(log ((Finset.univ.powersetCard A.card:Finset (Finset X)).card * hk (GF τ) (2*u) A A)/q) <=
   (∑ C∈Finset.univ.powersetCard A.card, log ((Finset.univ.powersetCard A.card:Finset (Finset X)).card * hk (GF τ) (2*u) A C + δ))/
    (Finset.univ.powersetCard A.card:Finset (Finset X)).card:=by
 set Ξ:Finset (Finset X):=Finset.univ.powersetCard A.card with hΞd
 have hA:A∈Ξ:=mem_powersetCard.mpr ⟨subset_univ _, rfl⟩
 have hne:Ξ.Nonempty:=⟨A, hA⟩
 have hN:(0:ℝ) < Ξ.card:=by exact_mod_cast hne.card_pos
 have hΞ:∀ (σ:Equiv.Perm X), ∀ C∈Ξ, C.image σ∈Ξ:=by
  intro σ C hC
  refine mem_powersetCard.mpr ⟨subset_univ _, ?_⟩
  rw [Finset.card_image_of_injective _ σ.injective]; exact (mem_powersetCard.mp hC).2
 set N:ℝ:=(Ξ.card:ℝ) with hNd
 set W:=N * hk (GF τ) (2*u) A A with hWd
 have hPp:0 < hk (GF τ) (2*u) A A:=lt_of_lt_of_le (by positivity) (psi_low τ hτ u A)
 have hW:0 < W:=mul_pos hN hPp
 let g:Finset X->ℝ:=fun C => N * hk (GF τ) u A C + δ
 have hψ:∀ C, 0<=N * hk (GF τ) u A C:=fun C => mul_nonneg hN.le (PF_nonneg τ hu.le A C)
 have hg:∀ C, 0 < g C:=fun C => by have:=hψ C; simp only [g]; linarith
 have h:=rh τ hτ Ξ hΞ hne hK hK0 g hg hq0 hq hu hqu
 have e:∀ C, hh τ g u C = N * hk (GF τ) (2*u) A C + δ:=by
  intro C
  unfold hh
  simp only [g, mul_add]
  rw [sum_add_distrib, <-sum_mul, PF_row, one_mul, two_mul, hk_plus, Matrix.mul_apply, mul_sum]
  congr 1
  exact sum_congr rfl fun D _ => by rw [PF_symm τ hτ u C D]; ring
 simp only [e] at h
 refine le_trans ?_ h
 have s1:∑ C∈Ξ, N * hk (GF τ) u A C = N:=by
  rw [<-mul_sum, slice_sum u A _ (PF_card τ u A), PF_row, mul_one]
 have s2:∑ C∈Ξ, (N * hk (GF τ) u A C)^2 = N * W:=by
  simp only [mul_pow]
  rw [<-mul_sum, slice_sum u A _ (fun C hC => by rw [PF_card τ u A C hC]; norm_num), psi_sq τ hτ]; ring
 have h1:W^(q-1)<=(∑ C∈Ξ, g C^q)/Ξ.card:=by
  rw [le_div_iff₀ hN]
  calc W^(q-1) * N = ∑ C∈Ξ, W^(q-1) * (N * hk (GF τ) u A C - (1-q)*((N * hk (GF τ) u A C)^2/W - N * hk (GF τ) u A C)):=by
        rw [<-mul_sum]
        congr 1
        have h3:∀ C∈Ξ, N * hk (GF τ) u A C - (1-q)*((N * hk (GF τ) u A C)^2/W - N * hk (GF τ) u A C) =
         (2-q) * (N * hk (GF τ) u A C) - ((1-q)/W) * (N * hk (GF τ) u A C)^2:=fun C _ => by ring
        rw [sum_congr rfl h3, sum_sub_distrib, <-mul_sum Ξ _ (2-q), <-mul_sum Ξ _ ((1-q)/W), s1, s2]
        field_simp; ring
   _<=_:=sum_le_sum fun C _ => (tang (hψ C) hW hq0 (by linarith)).trans
    (Real.rpow_le_rpow (hψ C) (by simp only [g]; linarith) hq0.le)
 have h2:=log_le_log (rpow_pos_of_pos hW _) h1
 rw [log_rpow hW] at h2
 have hW1:1<=W:=by
  have h3:=Finset.sum_mul_sq_le_sq_mul_sq Ξ (fun C => N * hk (GF τ) u A C) (fun _ => (1:ℝ))
  simp only [mul_one, one_pow, sum_const, nsmul_eq_mul] at h3
  rw [s1, s2] at h3
  have h4:N^2 * 1<=N^2 * W:=by calc _ = N^2:=by ring
   _<=_:=h3
   _ = _:=by rw [<-hNd]; ring
  exact le_of_mul_le_mul_left h4 (by positivity)
 have h3:=Real.log_nonneg hW1
 rw [<-neg_div]
 refine div_le_div_of_nonneg_right (le_trans ?_ h2) hq0.le
 nlinarith
include hτ in
theorem lower {K:ℝ} (A B:Finset X) (hAB:A.card = B.card)
  (hK:∀ φ:Finset X->ℝ, ent (Finset.univ.powersetCard A.card) (fun C => φ C^2) <=
   K * ∑ C∈Finset.univ.powersetCard A.card, ∑ i, (φ C - φ (C.image (τ i)))^2) (hK0:0<=K)
  {q u:ℝ} (hq0:0 < q) (hq:q<=1/2) (hu:0 < u) (hqu:4*K*q<=u) :
  0 < hk (GF τ) (4*u) A B ∧
  -(log ((Finset.univ.powersetCard A.card:Finset (Finset X)).card * hk (GF τ) (2*u) A A)/q) +
   -(log ((Finset.univ.powersetCard A.card:Finset (Finset X)).card * hk (GF τ) (2*u) B B)/q) <=
   log ((Finset.univ.powersetCard A.card:Finset (Finset X)).card * hk (GF τ) (4*u) A B):=by
 have hA:=fun δ (hδ:0 < δ) => one_side τ hτ A hK hK0 hq0 hq hu hqu hδ
 have hB:=fun δ (hδ:0 < δ) => one_side τ hτ B (by rw [<-hAB]; exact hK) hK0 hq0 hq hu hqu hδ
 rw [<-hAB] at hB
 set Ξ:Finset (Finset X):=Finset.univ.powersetCard A.card with hΞd
 have hne:Ξ.Nonempty:=⟨A, mem_powersetCard.mpr ⟨subset_univ _, rfl⟩⟩
 have hN:(0:ℝ) < Ξ.card:=by exact_mod_cast hne.card_pos
 set N:ℝ:=(Ξ.card:ℝ) with hNd
 set a:Finset X->ℝ:=fun C => hk (GF τ) (2*u) A C with ha
 set b:Finset X->ℝ:=fun C => hk (GF τ) (2*u) B C with hb
 have ha0:∀ C, 0<=a C:=fun C => PF_nonneg τ (by positivity) A C
 have hb0:∀ C, 0<=b C:=fun C => PF_nonneg τ (by positivity) B C
 set c:=-(log (N * a A)/q) + -(log (N * b B)/q) with hc
 have sa:∑ C∈Ξ, a C = 1:=by rw [slice_sum u A _ (PF_card τ _ A), PF_row]
 have sb:∑ C∈Ξ, b C = 1:=by rw [hΞd, hAB, slice_sum u B _ (PF_card τ _ B), PF_row]
 have sab:∑ C∈Ξ, a C * b C = hk (GF τ) (4*u) A B:=by
  rw [slice_sum u A _ (fun C hC => by simp only [ha]; rw [PF_card τ _ A C hC, zero_mul]), show 4*u = 2*u+2*u by ring, hk_plus, Matrix.mul_apply]
  exact sum_congr rfl fun C _ => by rw [PF_symm τ hτ (2*u) C B]
 have key:∀ δ, 0 < δ->exp c<=N * hk (GF τ) (4*u) A B + 2*δ + δ^2:=by
  intro δ hδ
  have h1:=add_le_add (hA δ hδ) (hB δ hδ)
  rw [<-add_div, <-sum_add_distrib] at h1
  have hpa:∀ C, 0 < N * a C + δ:=fun C => by have:=mul_nonneg hN.le (ha0 C); linarith
  have hpb:∀ C, 0 < N * b C + δ:=fun C => by have:=mul_nonneg hN.le (hb0 C); linarith
  set F:Finset X->ℝ:=fun C => (N * a C + δ) * (N * b C + δ) with hF
  have hFp:∀ C, 0 < F C:=fun C => mul_pos (hpa C) (hpb C)
  set S:=(∑ C∈Ξ, F C)/N with hS
  have hSp:0 < S:=div_pos (sum_pos (fun C _ => hFp C) hne) hN
  have h2:(∑ C∈Ξ, (log (N * a C + δ) + log (N * b C + δ)))/N<=log S:=by
   rw [div_le_iff₀ hN]
   have h3:∀ C∈Ξ, log (N * a C + δ) + log (N * b C + δ)<=log S + (F C/S - 1):=by
    intro C _
    rw [<-log_mul (hpa C).ne' (hpb C).ne']
    have:=log_le_sub_one_of_pos (div_pos (hFp C) hSp)
    rw [log_div (hFp C).ne' hSp.ne'] at this
    change log (F C)<=_; linarith
   refine (sum_le_sum h3).trans (le_of_eq ?_)
   rw [sum_add_distrib, sum_sub_distrib, <-sum_div, sum_const, sum_const, nsmul_eq_mul, nsmul_eq_mul]
   have hT:0 < ∑ C∈Ξ, F C:=sum_pos (fun C _ => hFp C) hne
   have:(∑ C∈Ξ, F C)/S = N:=by rw [hS]; exact div_div_cancel₀ hT.ne'
   rw [this, <-hNd]; ring
  have h4:S = N * hk (GF τ) (4*u) A B + 2*δ + δ^2:=by
   have:∑ C∈Ξ, F C = N^2 * hk (GF τ) (4*u) A B + N*δ*1 + N*δ*1 + N*δ^2:=by
    have:∀ C∈Ξ, F C = N^2 * (a C * b C) + N*δ*a C + N*δ*b C + δ^2:=fun C _ => by simp only [hF]; ring
    rw [sum_congr rfl this, sum_add_distrib, sum_add_distrib, sum_add_distrib, <-mul_sum, <-mul_sum,
     <-mul_sum, sum_const, nsmul_eq_mul, sab, sa, sb, <-hNd]
   rw [hS, this]; field_simp; ring
  rw [<-h4]
  exact (Real.le_log_iff_exp_le hSp).mp (h1.trans h2)
 have lim:exp c<=N * hk (GF τ) (4*u) A B:=by
  have h1:Tendsto (fun δ:ℝ => N * hk (GF τ) (4*u) A B + 2*δ + δ^2) (𝓝[>] 0) (𝓝 (N * hk (GF τ) (4*u) A B + 2*0 + 0^2)):=by
   have:Continuous fun δ:ℝ => N * hk (GF τ) (4*u) A B + 2*δ + δ^2:=by fun_prop
   exact (this.tendsto 0).mono_left nhdsWithin_le_nhds
  have h2:=ge_of_tendsto h1 (eventually_nhdsWithin_of_forall fun δ hδ => key δ hδ)
  simpa using h2
 have hp:0 < N * hk (GF τ) (4*u) A B:=lt_of_lt_of_le (exp_pos _) lim
 exact ⟨(mul_pos_iff_of_pos_left hN).mp hp, (Real.le_log_iff_exp_le hp).mpr lim⟩
end low
lemma log_choose {V p:ℕ} (hp:0 < p) (hpV:p < V) :
  log (V.choose p)<=-(H2 ((p:ℝ)/V) * V):=by
 have hV:(0:ℝ) < V:=by exact_mod_cast hp.trans hpV
 have hp':(0:ℝ) < p:=by exact_mod_cast hp
 have hq':(p:ℝ) < V:=by exact_mod_cast hpV
 set x:=(p:ℝ)/V with hx
 have hx0:0 < x:=by positivity
 have hx1:0 < 1-x:=by rw [hx, sub_pos, div_lt_one hV]; exact hq'
 have h1:x^p * (1-x)^(V-p) * (V.choose p:ℝ)<=1:=by
  have h2:=add_pow x (1-x) V
  rw [add_sub_cancel, one_pow] at h2
  have hm:p∈Finset.range (V+1):=mem_range.mpr (by omega)
  have h3:=single_le_sum (f:=fun j => x^j * (1-x)^(V-j) * (V.choose j:ℝ)) (s:=Finset.range (V+1))
   (fun j _ => mul_nonneg (mul_nonneg (pow_nonneg hx0.le _) (pow_nonneg hx1.le _)) (Nat.cast_nonneg _)) hm
  exact h3.trans h2.symm.le
 have hc:(0:ℝ) < V.choose p:=by exact_mod_cast Nat.choose_pos hpV.le
 have h2:=Real.log_nonpos (by positivity) h1
 rw [log_mul (by positivity) hc.ne', log_mul (by positivity) (by positivity), log_pow, log_pow,
  Nat.cast_sub hpV.le] at h2
 have h3:H2 x * V = p * log x + ((V:ℝ)-p) * log (1-x):=by
  have:(p:ℝ) = x*V:=by rw [hx]; field_simp
  unfold H2; rw [this]; ring
 linarith
theorem endpoint (A B:∀ l:ℕ, Finset (Xt (l+3))) {m t:ℝ} (hm0:0 < m) (hm1:m < 1) (ht:0 < t)
  (hc:∀ l, (A l).card = (B l).card)
  (h0:Tendsto (fun l => ((A l).card:ℝ)/((l+3:ℕ):ℝ)^3) atTop (𝓝 m))
  (hA:∀ k:Fin 3->ℤ, k ≠ 0->Tendsto (fun l => ‖Fh (l+3) (A l) k‖/((l+3:ℕ):ℝ)^3) atTop (𝓝 0))
  (hB:∀ k:Fin 3->ℤ, k ≠ 0->Tendsto (fun l => ‖Fh (l+3) (B l) k‖/((l+3:ℕ):ℝ)^3) atTop (𝓝 0)) :
  Tendsto (fun l => log (hk (GF (FSM.tau (l+3))) (t*((l+3:ℕ):ℝ)^2) (A l) (B l))/((l+3:ℕ):ℝ)^3) atTop (𝓝 (H2 m)):=by
 have h0B:Tendsto (fun l => ((B l).card:ℝ)/((l+3:ℕ):ℝ)^3) atTop (𝓝 m):=by simpa only [hc] using h0
 obtain ⟨θ, hθ, hθ1, hθ2⟩:∃ θ:ℝ, 0 < θ ∧ θ < m ∧ θ < 1-m:=
  ⟨min m (1-m)/2, by have:=lt_min hm0 (sub_pos.mpr hm1); positivity,
   by have:=lt_min hm0 (sub_pos.mpr hm1); have:=min_le_left m (1-m); linarith,
   by have:=lt_min hm0 (sub_pos.mpr hm1); have:=min_le_right m (1-m); linarith⟩
 obtain ⟨q, hq0, hq1, hq2⟩:∃ q:ℝ, 0 < q ∧ q<=1/2 ∧ q<=t*θ/64000:=
  ⟨min (1/2) (t*θ/64000), by positivity, min_le_left _ _, min_le_right _ _⟩
 have hH:Tendsto (fun l => H2 (((A l).card:ℝ)/((l+3:ℕ):ℝ)^3)) atTop (𝓝 (H2 m)):=by
  have:ContinuousAt H2 m:=by
   unfold H2
   exact (continuousAt_id.mul (Real.continuousAt_log hm0.ne')).add
    ((continuousAt_const.sub continuousAt_id).mul (ContinuousAt.log (continuousAt_const.sub continuousAt_id) (sub_pos.mpr hm1).ne'))
  exact this.tendsto.comp h0
 rw [Metric.tendsto_nhds]
 intro ε hε
 set η:=ε*q/16 with hη
 have hη0:0 < η:=by positivity
 have hηe:η<=ε/32:=by rw [hη]; have:=mul_le_mul_of_nonneg_left hq1 hε.le; linarith
 filter_upwards [asym A hm0 hm1 (show 0 < t/2 by positivity) h0 hA hη0, asym B hm0 hm1 (show 0 < t/2 by positivity) h0B hB hη0,
  asym A hm0 hm1 (show 0 < t/4 by positivity) h0 hA hη0, asym B hm0 hm1 (show 0 < t/4 by positivity) h0B hB hη0,
  h0.eventually (lt_mem_nhds hθ1), h0.eventually (gt_mem_nhds (show m < 1-θ by linarith)),
  (Metric.tendsto_nhds.mp hH) η hη0] with l a1 a2 a3 a4 d1 d2 d3
 set L:=l+3 with hL
 have hLp:(0:ℝ) < (L:ℝ):=by rw [hL]; positivity
 set V:ℝ:=(L:ℝ)^3 with hV
 have hVp:0 < V:=by positivity
 have hcard:Fintype.card (Xt L) = L^3:=by simp [ZMod.card]
 set p:=(A l).card with hp
 have hp1:θ*V < p:=by rwa [lt_div_iff₀ hVp] at d1
 have hp2:(p:ℝ) < (1-θ)*V:=by rwa [div_lt_iff₀ hVp] at d2
 have hp0:0 < p:=by
  have:(0:ℝ) < p:=lt_trans (by positivity) hp1
  exact_mod_cast this
 have hpV:p < L^3:=by
  have:(p:ℝ) < V:=by have:=mul_pos hθ hVp; linarith
  rw [hV] at this; exact_mod_cast this
 set u:=t/4*(L:ℝ)^2 with hu
 have hu0:0 < u:=by positivity
 have hlsi:=fun φ => lsi_torus L p hθ hp1.le (by linarith) φ
 have hKq:4*((4000/θ)*(L:ℝ)^2)*q<=u:=by
  have h1:4*((4000/θ)*(L:ℝ)^2)*q<=4*((4000/θ)*(L:ℝ)^2)*(t*θ/64000):=mul_le_mul_of_nonneg_left hq2 (by positivity)
  refine h1.trans (le_of_eq ?_)
  rw [hu]; field_simp; norm_num
 obtain ⟨pos, low⟩:=lower (FSM.tau L) tau_sw (A l) (B l) (hc l) hlsi (by positivity) hq0 hq1 hu0 hKq
 have eN:((Finset.univ.powersetCard p:Finset (Finset (Xt L))).card:ℝ) = ((L^3).choose p:ℝ):=by
  rw [card_powersetCard, card_univ, hcard]
 rw [<-hp, eN] at low
 set N:ℝ:=((L^3).choose p:ℝ) with hN
 have hN0:0 < N:=by rw [hN]; exact_mod_cast Nat.choose_pos hpV.le
 have hlN:log N<=-(H2 ((p:ℝ)/V) * V):=by
  have:=log_choose hp0 hpV
  push_cast at this; exact this
 have e4:4*u = t*(L:ℝ)^2:=by rw [hu]; ring
 have e5:2*(t/2*(L:ℝ)^2) = t*(L:ℝ)^2:=by ring
 rw [e4] at pos low
 rw [e5] at a1 a2
 have PA:0 < hk (GF (FSM.tau L)) (2*u) (A l) (A l):=lt_of_lt_of_le (by positivity) (psi_low _ tau_sw u (A l))
 have PB:0 < hk (GF (FSM.tau L)) (2*u) (B l) (B l):=lt_of_lt_of_le (by positivity) (psi_low _ tau_sw u (B l))
 rw [log_mul hN0.ne' PA.ne', log_mul hN0.ne' PB.ne', log_mul hN0.ne' pos.ne'] at low
 rw [dist_eq] at d3 ⊢
 obtain ⟨d4, d5⟩:=abs_lt.mp d3
 have hW:∀ y, y<=(H2 m + η)*V->(log N + y)/q<=(ε/8)*V:=by
  intro y hy
  rw [div_le_iff₀ hq0]
  have h1:(ε/8)*V*q = (2*η)*V:=by rw [hη]; ring
  rw [h1]
  have h2:(H2 m - η)*V<=H2 ((p:ℝ)/V) * V:=mul_le_mul_of_nonneg_right (by linarith) hVp.le
  linarith
 have w1:=hW _ a3
 have w2:=hW _ a4
 have h2:(H2 m - η)*V<=H2 ((p:ℝ)/V) * V:=mul_le_mul_of_nonneg_right (by linarith) hVp.le
 have hηV:η*V<=ε/32*V:=mul_le_mul_of_nonneg_right hηe hVp.le
 have hlow:(H2 m - ε/2)*V<=log (hk (GF (FSM.tau L)) (t*(L:ℝ)^2) (A l) (B l)):=by
  have:=mul_pos hε hVp
  linarith
 have hup:log (hk (GF (FSM.tau L)) (t*(L:ℝ)^2) (A l) (B l))<=(H2 m + η)*V:=by
  have h1:=hk_diag_sq (GF (FSM.tau L)) (GF_tr _ tau_sw) (t*(L:ℝ)^2) (A l) (B l)
  have q1:0 < hk (GF (FSM.tau L)) (t*(L:ℝ)^2) (A l) (A l):=by
   have:=psi_low (FSM.tau L) tau_sw (t/2*(L:ℝ)^2) (A l); rw [e5] at this; exact lt_of_lt_of_le (by positivity) this
  have q2:0 < hk (GF (FSM.tau L)) (t*(L:ℝ)^2) (B l) (B l):=by
   have:=psi_low (FSM.tau L) tau_sw (t/2*(L:ℝ)^2) (B l); rw [e5] at this; exact lt_of_lt_of_le (by positivity) this
  have h2:=log_le_log (by positivity) h1
  rw [log_pow, log_mul q1.ne' q2.ne'] at h2
  push_cast at h2; linarith
 rw [abs_lt]
 constructor
 . have:=(le_div_iff₀ hVp).mpr hlow; linarith
 . have:=(div_le_iff₀ hVp).mpr hup; linarith
end FME
end

theorem Conjectures.EdgePublic.FerroMicroscopicEndpointEntropy : (by
  classical
  exact (let X := fun l : ℕ => Fin 3 → ZMod (l+3)
let E := fun l : ℕ => X l × Fin 3
let V := fun l : ℕ => (l+3)^3
let tip := fun {l : ℕ} (e : E l) => fun i : Fin 3 => e.1 i + if i=e.2 then 1 else 0
let net := fun {l n : ℕ} (e : Fin n → E l) =>
 (List.finRange n).foldl (fun (a : Equiv.Perm (X l)) i => a.trans (Equiv.swap (e i).1 (tip (e i)))) 1
let len := fun {l : ℕ} (σ : Equiv.Perm (X l)) (x : X l) =>
 ((List.range (V l+1)).filter (fun j => decide (0<j ∧ (σ^j) x = x))).headD 0
let wt := fun {l : ℕ} (h : ℝ) (σ : Equiv.Perm (X l)) =>
 ∏ x, (2*Real.cosh (h*(len σ x:ℝ)/2))^((1:ℝ)/len σ x)
let tot := fun (l : ℕ) (β : ℝ) (f : Equiv.Perm (X l) → ℝ) =>
 ∑' n : ℕ, (β/2)^n/(n.factorial:ℝ)*(∑ e : Fin n → E l, f (net e))
let av := fun (l : ℕ) (β h : ℝ) (f : Equiv.Perm (X l) → ℝ) =>
 tot l β (fun σ => wt h σ*f σ)/tot l β (wt h)

let R := fun l : ℕ => (l:ℝ)+3
let gap := fun l => 1-Real.cos (2*Real.pi/R l)
let bg := fun (l : ℕ) (t : ℝ) (f : Equiv.Perm (X l) → ℝ) =>
 Real.exp (-3*(V l:ℝ)*t/2)*tot l t f
let Z := fun l t => bg l t (wt 0)

∀ m t : ℝ, 0 < m → m < 1 → 0 < t →
let weak := fun A : (l : ℕ) → Finset (X l) =>
 ∀ k : Fin 3 → ℤ, Filter.Tendsto (fun l =>
 (∑ x ∈ A l, Complex.exp (Complex.I*((2*Real.pi*(∑ i, (k i:ℝ)*(x i).val)/R l:ℝ):ℂ)))/
 ((V l:ℝ):ℂ)) Filter.atTop (nhds (if k = 0 then (m:ℂ) else 0))
∀ A B : (l : ℕ) → Finset (X l), weak A → weak B → (∀ l, (A l).card = (B l).card) →
 Filter.Tendsto (fun l => Real.log (bg l (t*R l^2)
  (fun σ => if (A l).image σ = B l then 1 else 0))/(V l:ℝ))
 Filter.atTop (nhds (m*Real.log m+(1-m)*Real.log (1-m))))) := by
  classical
  intro X E V tip net len wt tot av R gap bg Z m t hm0 hm1 ht weak A B hA hB hc
  have hR : ∀ l, R l = ((l+3:ℕ):ℝ) := fun l => by simp only [R]; push_cast; rfl
  have hV : ∀ l, (V l:ℝ) = ((l+3:ℕ):ℝ)^3 := fun l => by simp only [V]; push_cast; rfl
  have hn : ∀ C : (l : ℕ) → Finset (X l), weak C → ∀ k : Fin 3 → ℤ, k ≠ 0 →
      Filter.Tendsto (fun l => ‖FME.Fh (l+3) (C l) k‖/((l+3:ℕ):ℝ)^3) Filter.atTop (nhds 0) := by
    intro C hC k hk
    have h := (hC k).norm
    rw [ite_eq_right hk, norm_zero] at h
    refine h.congr fun l => ?_
    rw [norm_div, Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg (Nat.cast_nonneg _), hV]
    simp only [hR]; rfl
  have h0 : Filter.Tendsto (fun l => ((A l).card:ℝ)/((l+3:ℕ):ℝ)^3) Filter.atTop (nhds m) := by
    have h := (Complex.continuous_re.tendsto _).comp (hA 0)
    rw [ite_eq_left rfl, Complex.ofReal_re] at h
    refine h.congr fun l => ?_
    simp only [Function.comp, Pi.zero_apply, Int.cast_zero, zero_mul, Finset.sum_const_zero, mul_zero, zero_div, Complex.ofReal_zero,
      Complex.exp_zero, Finset.sum_const, nsmul_eq_mul, mul_one]
    rw [← hV, ← Complex.ofReal_natCast, ← Complex.ofReal_div, Complex.ofReal_re]
  refine (FME.endpoint A B hm0 hm1 ht hc h0 (hn A hA) (hn B hB)).congr fun l => ?_
  rw [hV, FME.PF_rep]
  have hcE : (Fintype.card (FSM.Tor (l+3) × Fin 3):ℝ) = 3 * (V l:ℝ) := by
    rw [hV]; simp [ZMod.card]; ring
  rw [hcE]
  simp only [bg, tot, hR, FSM.totf]
  congr 3
  ring_nf
