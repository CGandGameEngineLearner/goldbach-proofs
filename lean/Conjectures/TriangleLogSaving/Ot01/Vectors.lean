import Conjectures.TriangleLogSaving.Ot01.Base

namespace OT01
open Finset

/- Two integer directions annihilate every original row of B.
   The first table stores their entries in thirteen-bit digits with bias
   4096. The second gives the target sums used in the probe checks. -/
private def packed : ℕ → ℕ
  | 0 => 0x42cdf48f4d808c171fd10187864401fdef17700c3a5f4b0698ffc3d2030ef5800442e000fe87503c721c905b78044c9e871608d243d213ef6191bc7d1fdef7082840020011ff78640ea0b7022808be5e07d000874bd361670007d24061cb8f17885c3d1deaf0c7cbbfa1c18e017f7be95ec30187f44581e01011800440217b0e96b9ba81f6109f834c7fde190f46e4bd360b910b8723c71f4900082dbb3a1e8fc2700c2cde18fa58483e5e030fde77ac1a5fd0f6184fcb0e4d70bd7124391b931a58b045d60010007debd69e38fcf857b58dd9cea078044024eefb08d1c5be120e5c7864615ee2e0c6bf3f0a1e93af869c045f530b185d33e6001014875c16250af026d43d05eef0008c6ba2de00ded7da3f7a84ce0c
  | 1 => 0x436a0aaf26845beae5e2d0fb83c88deeaf4969242dd0fee1896e23e64e0ec380044f6000d9074caf928397816eebbbb17716765e23e6978b44634c7d1eeb5186e2c0020012dcb83bc96f03086845c7a221700085bbc9a1b500082ab43e688f4989ea3e5d877078f43641c18d247baa1fd689270978c59dbbb08b800488ce8b0b7946ba664774bc70c4b72e0e8f99cbbc99f5713da0e2f920ab000bc0c4491f2ef5692436ae0e87f57447a1a1ef7a761b861b20b44a5e28d62f474583e507272ef0f8b3de5e00100059450857c8cbe79ecb06224e996eec88eaa323b7603d395d1344b83b835596e0c6f53bd51f301cc3317a606088ec48a9420019b682ee425ce84fa7fdc03b265000e44bd91bba7df929bdea60ae0c
  | _ => 0

def vec (i x : ℕ) : ℤ := (((packed i >>> (13*x)) % 8192 : ℕ) : ℤ) - 4096

private def targets : ℕ := 0x800400200100080040020010008004002001000800400180d06680040027850068004002c6522a66841ea00100080040020010008004002001000800400200100070d415abf52968004002001000800400200100034d477b830fcc95946aa0010008004002001000

def target (k i : ℕ) : ℤ := (((targets >>> (13*(2*k+i))) % 8192 : ℕ) : ℤ) - 4096

def coeff (x : ℕ) : ℤ := vec 0 x + 1048576 * vec 1 x
def total (C : Finset ℕ) : ℤ := ∑ x ∈ C, coeff x
def stripe (k : ℕ) : ℤ := target k 0 + 1048576 * target k 1
def color (C : Finset ℕ) (k : ℕ) := total C = stripe k ∨ total C = -stripe k

def component (C : Finset ℕ) (i : ℕ) : ℤ := ∑ x ∈ C, vec i x
def det (C F : Finset ℕ) : ℤ := component C 0 * component F 1 - component C 1 * component F 0

def cpt (m i : ℕ) : ℤ :=
  ((List.range 171).map fun x => if m.testBit x then vec i x else 0).sum

def mdet (m n : ℕ) : ℤ := cpt m 0 * cpt n 1 - cpt m 1 * cpt n 0

theorem cpt_mark {C : Finset ℕ} (h : C ⊆ D) (i : ℕ) :
    cpt (mark C) i = component C i := by
  change C ⊆ range 171 at h
  have e : (range 171).filter (fun x => (mark C).testBit x) = C := by
    ext x
    rw [mem_filter, mem_mark, and_iff_right_of_imp (fun hx => h hx)]
  unfold cpt
  rw [← List.sum_toFinset (fun x => if (mark C).testBit x then vec i x else 0)
    List.nodup_range, List.toFinset_range, ← sum_filter,e]
  rfl

theorem mdet_mark {C F : Finset ℕ} (h : C ⊆ D) (h' : F ⊆ D) :
    mdet (mark C) (mark F) = det C F := by
  simp only [mdet, det, cpt_mark h, cpt_mark h']

end OT01
