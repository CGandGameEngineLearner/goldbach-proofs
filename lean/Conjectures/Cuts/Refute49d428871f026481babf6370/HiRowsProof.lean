import Conjectures.Cuts.Refute49d428871f026481babf6370.HiRows
namespace RH.Hi
open Finset hiding fold
open OE OE.Hi
variable {U Y : ℕ → ℕ} {S : Finset ℕ}

open O3.Hi (includes code contains_all code_eq decode)

def Cover : Prop := ∀ u : Bool, (List.range 175).all (pairsFrom u) = true

lemma retrieve {u : Bool} {n r p t b z : ℕ} (hk : includes n r p = true)
    (hi : inspect u n r t b z = true) (ht : t ≤ p)
    (ha : active (z ^^^ (g (p/256) ^^^ g (p % 256))) = true) : b+p ∈ approved u := by
  induction n generalizing r with
  | zero => simp [includes] at hk
  | succ n ih =>
    have hp : p ≤ r % 65536 := by
      by_contra! hh
      simp [includes,hh] at hk
    simp only [includes,not_lt.mpr hp,ite_false,Bool.or_eq_true,beq_iff_eq] at hk
    simp only [inspect,not_lt.mpr (ht.trans hp),ite_false,Bool.and_eq_true] at hi
    rcases hk with rfl|hk
    · have he := hi.1
      rw [ha] at he
      simpa using he
    · exact ih hk hi.2

lemma fold_app (f : ℕ → ℕ) (l m : List ℕ) :
    fold f (l ++ m) = fold f l ^^^ fold f m := by
  induction l with
  | nil => simp [fold]
  | cons a l ih =>
    change f a ^^^ fold f (l ++ m) = f a ^^^ fold f l ^^^ fold f m
    rw [ih,Nat.xor_assoc]

lemma selected (done : Cover) {u : Bool} {a b d e : ℕ}
    (hab : a < b) (hbd : b < d) (hde : d < e) (he : e < 175)
    (hk : fold ep (prefRows u ++ [a,b,d,e]) = 0)
    (ha : active (fold g (prefRows u ++ [a,b,d,e])) = true) :
    prefRows u ++ [a,b,d,e] ∈ searchRows u := by
  have hj := List.all_eq_true.mp contains_all d (List.mem_range.mpr (by omega))
  have ht := List.all_eq_true.mp (done u) a (List.mem_range.mpr (by omega))
  have hf := List.all_eq_true.mp hj e (List.mem_range.mpr he)
  have hp := List.all_eq_true.mp ht b (List.mem_range.mpr (by omega))
  simp only [hde,hab,decide_true,Bool.not_true,Bool.false_or] at hf hp
  have heq : fold ep (prefRows u) ^^^ (code a ^^^ code b) = code d ^^^ code e := by
    rw [fold_app] at hk
    simp only [fold,List.foldr_cons,List.foldr_nil,Nat.xor_zero] at hk
    rw [code_eq _ (mem_range.mpr (by omega : a < 175)),
        code_eq _ (mem_range.mpr (by omega : b < 175)),
        code_eq _ (mem_range.mpr (by omega : d < 175)),
        code_eq _ (mem_range.mpr he)]
    apply Nat.xor_eq_zero_iff.mp
    rwa [Nat.xor_assoc,Nat.xor_assoc]
  unfold pair at hp
  rw [heq] at hp
  have hr : ((256*d+e)/256) = d := by omega
  have hs : (256*d+e) % 256 = e := by omega
  have he' : 65536*(256*a+b)+(256*d+e) ∈ approved u := by
    apply retrieve hf hp (by omega)
    rw [hr,hs,Nat.xor_assoc,Nat.xor_assoc]
    rw [fold_app] at ha
    simpa only [fold,List.foldr_cons,List.foldr_nil,Nat.xor_zero] using ha
  refine List.mem_map.mpr ⟨_,he',congrArg (fun l => prefRows u ++ l) ?_⟩
  simp only [decode,List.cons.injEq,and_true]
  omega

lemma mem_rows (done : Cover) {u : Bool} {l : List ℕ}
    (hl : l.Pairwise (· < ·)) (hr : ∀ i ∈ l, i < 175)
    (hc : l.length = 4) (hk : fold ep (prefRows u ++ l) = 0)
    (ha : active (fold g (prefRows u ++ l)) = true) :
    prefRows u ++ l ∈ searchRows u := by
  rcases l with _|⟨a,_|⟨b,_|⟨d,_|⟨e,l⟩⟩⟩⟩ <;> simp at hc
  subst l
  simp only [List.pairwise_cons,List.mem_cons,List.not_mem_nil,or_false] at hl
  simp at hl hr
  exact selected done (by tauto) (by tauto) (by tauto) (by tauto) hk ha

end RH.Hi

