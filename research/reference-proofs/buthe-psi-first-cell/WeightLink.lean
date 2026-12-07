import PackedRows
import BigValues

namespace ButheAnchor.Seven

def candidate (i : ℕ) : ℤ := if i<R then muValue (i+1) else
  largeValue (i-R+1)-largeValue (i-R+2)
def Agrees (c : ℕ→ℤ) (a n : ℕ) : Prop := ∀ i, a ≤ i → i < a+n → c i=candidate i

theorem agrees_join {l r : ℕ→ℤ} {a n m : ℕ} (h : Agrees l a n) (k : Agrees r (a+n) m) :
    Agrees (splitAt (a+n) l r) a (n+m) := by
  intro i le he
  by_cases b : i<a+n
  · simpa [splitAt,b] using h i le b
  · simpa [splitAt,b] using k i (by omega) (by omega)

private theorem slots_mask {x y bits n j : ℕ} (h : x%2^(bits*n)=y%2^(bits*n)) (bound : j<n) :
    slots x bits j=slots y bits j := by
  have d : (2^(bits*j)*2^bits) ∣ (2:ℕ)^(bits*n) := by
    rw [←pow_add,←Nat.mul_succ]; exact pow_dvd_pow _ (Nat.mul_le_mul_left _ bound)
  have eq := congrArg (fun v => v%(2^(bits*j)*2^bits)) h
  simp only [Nat.mod_mod_of_dvd _ d] at eq
  unfold slots; rw [Nat.shiftRight_eq_div_pow,Nat.shiftRight_eq_div_pow,
    ←Nat.mod_mul_right_div_self,←Nat.mod_mul_right_div_self,eq]

theorem high_link {a n w : ℕ} (hh : a+n ≤ R) (cap : a%256+n ≤ 256)
    (cert : w%2^(2*n)=(muWord (a/256) >>> (2*(a%256)))%2^(2*n)) :
    Agrees (decode w 2 1 a) a n := by
  intro i l u
  have q : i/256=a/256 := by omega
  have r : i%256=a%256+(i-a) := by omega
  have same := slots_mask (j:=i-a) cert (by omega)
  have comb : slots (muWord (a/256) >>> (2*(a%256))) 2 (i-a) =
      slots (muWord (i/256)) 2 (i%256) := by
    simp only [slots,←Nat.shiftRight_add,q,r,Nat.mul_add]
  rw [candidate,ite_eq_left (by omega : i<R)]
  simp only [muValue,Nat.add_one_sub_one]
  exact congrArg (fun v : ℕ => Int.ofNat v-1) (same.trans comb)

def diffRun : ℕ→ℕ→ℕ→ℕ→Bool
  | 0,_,_,_ => true
  | n+1,w,v,last =>
    (w%1048576 + (if n=0 then last else (v >>> 20)%1048576) == 524288+v%1048576) &&
    diffRun n (w >>> 20) (v >>> 20) last

private theorem shift_slot (w bits j : ℕ) :
    slots (w >>> bits) bits j=slots w bits (j+1) := by
  simp only [slots,←Nat.shiftRight_add,Nat.mul_add,Nat.mul_one,Nat.add_comm bits (bits*j)]

private theorem diff_slot {n w v last : ℕ} (h : diffRun n w v last=true) (j : ℕ) (hj : j<n) :
    slots w 20 j+(if j+1=n then last else slots v 20 (j+1))=524288+slots v 20 j := by
  induction n generalizing w v j with
  | zero => omega
  | succ n ih =>
    simp only [diffRun,Bool.and_eq_true,beq_iff_eq] at h
    cases j with
    | zero =>
      by_cases hn : n=0
      · subst n; simpa [slots] using h.1
      · simpa [slots,hn,show 1≠n+1 by omega] using h.1
    | succ j =>
      have z := ih h.2 j (by omega)
      simp only [shift_slot] at z
      simpa only [Nat.succ_inj] using z

def largeDigit (i : ℕ) := slots (largeWord (i/128)) 20 (i%128)

theorem low_link {a n w : ℕ} (lo : R ≤ a) (aligned : (a-R)%128=0) (cap : n≤128)
    (cert : diffRun n w (largeWord ((a-R)/128)) (largeDigit (a-R+n))=true) :
    Agrees (decode w 20 524288 a) a n := by
  intro i l h
  let j := i-a
  have jlt : j<n := by dsimp [j]; omega
  have idx : i-R=a-R+j := by dsimp [j]; omega
  have digit {k : ℕ} (hk : k<128) : largeDigit (a-R+k)=slots (largeWord ((a-R)/128)) 20 k := by
    unfold largeDigit
    rw [show (a-R+k)/128=(a-R)/128 by omega,show (a-R+k)%128=k by omega]
  have values (k : ℕ) : largeValue (k+1)=Int.ofNat (largeDigit k)-524288 := by
    simp only [largeValue,largeDigit,Nat.add_one_sub_one]
  rw [candidate,ite_eq_right (by omega : ¬i<R),values,show i-R+2=(i-R+1)+1 by omega,values,idx]
  change Int.ofNat (slots w 20 j)-524288 = _
  rw [digit (by omega : j<128)]
  have v := diff_slot cert j jlt
  by_cases last : j+1=n
  · rw [if_pos last] at v
    rw [show a-R+j+1=a-R+n by omega]
    change (slots w 20 j:ℤ)-524288 = ((_:ℕ):ℤ)-524288-(((_:ℕ):ℤ)-524288)
    omega
  · rw [if_neg last] at v
    rw [Nat.add_assoc,digit (by omega : j+1<128)]
    change (slots w 20 j:ℤ)-524288 = ((_:ℕ):ℤ)-524288-(((_:ℕ):ℤ)-524288)
    omega

end ButheAnchor.Seven
