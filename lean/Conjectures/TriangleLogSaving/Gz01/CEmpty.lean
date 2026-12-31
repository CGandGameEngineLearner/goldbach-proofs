import Conjectures.TriangleLogSaving.Gz01.CertBase

namespace Gz01

def emptyShifts0 : List (Bool × Nat) := [(false, 83), (false, 89), (false, 92), (false, 95), (false, 97), (false, 98), (false, 101), (false, 104), (false, 106), (false, 107), (false, 109), (false, 110), (false, 111), (false, 112), (false, 113), (false, 114), (false, 115), (false, 116), (false, 117), (false, 118), (false, 119), (false, 120), (false, 121), (false, 122), (false, 123), (false, 124), (false, 125), (false, 126), (false, 127), (true, 74), (true, 83), (true, 89), (true, 92), (true, 97), (true, 98), (true, 100), (true, 101), (true, 103), (true, 104), (true, 106), (true, 107), (true, 108), (true, 109), (true, 110), (true, 111), (true, 112), (true, 113), (true, 114), (true, 115), (true, 116), (true, 117), (true, 118), (true, 119), (true, 120), (true, 121), (true, 122), (true, 123), (true, 124), (true, 125), (true, 126), (true, 127)]

set_option maxHeartbeats 4000000 in
theorem ok_empty0 : emptyShifts0.all (fun p => checkShift 0 B128 U128 Blist p.1 p.2 []) = true := rfl

def emptyShifts1 : List (Bool × Nat) := [(false, 120), (false, 121), (false, 122), (false, 123), (false, 124), (false, 125), (false, 126), (false, 127), (true, 114), (true, 115), (true, 116), (true, 117), (true, 118), (true, 119), (true, 120), (true, 121), (true, 122), (true, 123), (true, 124), (true, 125), (true, 126), (true, 127)]

set_option maxHeartbeats 4000000 in
theorem ok_empty1 : emptyShifts1.all (fun p => checkShift 1 B128 I128 Blist p.1 p.2 []) = true := rfl

def emptyShifts2 : List (Bool × Nat) := [(false, 83), (false, 89), (false, 97), (false, 98), (false, 101), (false, 104), (false, 106), (false, 107), (false, 109), (false, 110), (false, 111), (false, 112), (false, 113), (false, 114), (false, 115), (false, 116), (false, 117), (false, 118), (false, 119), (false, 120), (false, 121), (false, 122), (false, 123), (false, 124), (false, 125), (false, 126), (false, 127)]

set_option maxHeartbeats 4000000 in
theorem ok_empty2 : emptyShifts2.all (fun p => checkShift 2 U128 U128 Ulist p.1 p.2 []) = true := rfl

end Gz01
