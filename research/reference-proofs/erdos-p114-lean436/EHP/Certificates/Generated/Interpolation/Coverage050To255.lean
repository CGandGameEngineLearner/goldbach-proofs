module

public import EHP.Certificates.Generated.Interpolation.Range050To063
public import EHP.Certificates.Generated.Interpolation.Range064To079
public import EHP.Certificates.Generated.Interpolation.Range080To095
public import EHP.Certificates.Generated.Interpolation.Range096To111
public import EHP.Certificates.Generated.Interpolation.Range112To127
public import EHP.Certificates.Generated.Interpolation.Range128To143
public import EHP.Certificates.Generated.Interpolation.Range144To159
public import EHP.Certificates.Generated.Interpolation.Range160To175
public import EHP.Certificates.Generated.Interpolation.Range176To191
public import EHP.Certificates.Generated.Interpolation.Range192To207
public import EHP.Certificates.Generated.Interpolation.Range208To223
public import EHP.Certificates.Generated.Interpolation.Range224To239
public import EHP.Certificates.Generated.Interpolation.Range240To255

@[expose] public section
namespace EHP

set_option maxRecDepth 20000
set_option maxHeartbeats 4000000

theorem finite_interpolation_witness_50_255 (n : ℕ) (hlo : 50≤n) (hhi : n≤255) :
    ∃ w : Certificates.InterpolationRow, w.valid n := by
  by_cases hb63 : n≤63
  · exact Certificates.Interpolation.rows050To063 n (by omega) hb63
  by_cases hb79 : n≤79
  · exact Certificates.Interpolation.rows064To079 n (by omega) hb79
  by_cases hb95 : n≤95
  · exact Certificates.Interpolation.rows080To095 n (by omega) hb95
  by_cases hb111 : n≤111
  · exact Certificates.Interpolation.rows096To111 n (by omega) hb111
  by_cases hb127 : n≤127
  · exact Certificates.Interpolation.rows112To127 n (by omega) hb127
  by_cases hb143 : n≤143
  · exact Certificates.Interpolation.rows128To143 n (by omega) hb143
  by_cases hb159 : n≤159
  · exact Certificates.Interpolation.rows144To159 n (by omega) hb159
  by_cases hb175 : n≤175
  · exact Certificates.Interpolation.rows160To175 n (by omega) hb175
  by_cases hb191 : n≤191
  · exact Certificates.Interpolation.rows176To191 n (by omega) hb191
  by_cases hb207 : n≤207
  · exact Certificates.Interpolation.rows192To207 n (by omega) hb207
  by_cases hb223 : n≤223
  · exact Certificates.Interpolation.rows208To223 n (by omega) hb223
  by_cases hb239 : n≤239
  · exact Certificates.Interpolation.rows224To239 n (by omega) hb239
  exact Certificates.Interpolation.rows240To255 n (by omega) hhi

end EHP
