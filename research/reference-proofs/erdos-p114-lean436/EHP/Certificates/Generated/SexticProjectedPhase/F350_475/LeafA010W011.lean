module

public import EHP.Certificates.Generated.SexticProjectedPhase.F350_475.RowsA010W011I224
public import EHP.Certificates.Generated.SexticProjectedPhase.F350_475.RowsA010W011I240
public import EHP.Certificates.Generated.SexticProjectedPhase.F350_475.MassA010W011I24
public import EHP.Certificates.Generated.SexticProjectedPhase.F350_475.MassA010W011I28

@[expose] public section
namespace EHP.Certificates.SexticProjectedPhase.F350_475
open EHP.Certificates.SexticPhase

set_option Elab.async false
set_option maxHeartbeats 50000000
set_option maxRecDepth 60000

private theorem rowsA010W011B000T032 : Rows grid tA010W011 10 11 0 32 :=
  rows_join (l:=0) (m:=16) (u:=32) blockA010W011I000 blockA010W011I016

private theorem rowsA010W011B032T064 : Rows grid tA010W011 10 11 32 64 :=
  rows_join (l:=32) (m:=48) (u:=64) blockA010W011I032 blockA010W011I048

private theorem rowsA010W011B064T096 : Rows grid tA010W011 10 11 64 96 :=
  rows_join (l:=64) (m:=80) (u:=96) blockA010W011I064 blockA010W011I080

private theorem rowsA010W011B096T128 : Rows grid tA010W011 10 11 96 128 :=
  rows_join (l:=96) (m:=112) (u:=128) blockA010W011I096 blockA010W011I112

private theorem rowsA010W011B128T160 : Rows grid tA010W011 10 11 128 160 :=
  rows_join (l:=128) (m:=144) (u:=160) blockA010W011I128 blockA010W011I144

private theorem rowsA010W011B160T192 : Rows grid tA010W011 10 11 160 192 :=
  rows_join (l:=160) (m:=176) (u:=192) blockA010W011I160 blockA010W011I176

private theorem rowsA010W011B192T224 : Rows grid tA010W011 10 11 192 224 :=
  rows_join (l:=192) (m:=208) (u:=224) blockA010W011I192 blockA010W011I208

private theorem rowsA010W011B224T256 : Rows grid tA010W011 10 11 224 256 :=
  rows_join (l:=224) (m:=240) (u:=256) blockA010W011I224 blockA010W011I240

private theorem rowsA010W011B000T064 : Rows grid tA010W011 10 11 0 64 :=
  rows_join (l:=0) (m:=32) (u:=64) rowsA010W011B000T032 rowsA010W011B032T064

private theorem rowsA010W011B064T128 : Rows grid tA010W011 10 11 64 128 :=
  rows_join (l:=64) (m:=96) (u:=128) rowsA010W011B064T096 rowsA010W011B096T128

private theorem rowsA010W011B128T192 : Rows grid tA010W011 10 11 128 192 :=
  rows_join (l:=128) (m:=160) (u:=192) rowsA010W011B128T160 rowsA010W011B160T192

private theorem rowsA010W011B192T256 : Rows grid tA010W011 10 11 192 256 :=
  rows_join (l:=192) (m:=224) (u:=256) rowsA010W011B192T224 rowsA010W011B224T256

private theorem rowsA010W011B000T128 : Rows grid tA010W011 10 11 0 128 :=
  rows_join (l:=0) (m:=64) (u:=128) rowsA010W011B000T064 rowsA010W011B064T128

private theorem rowsA010W011B128T256 : Rows grid tA010W011 10 11 128 256 :=
  rows_join (l:=128) (m:=192) (u:=256) rowsA010W011B128T192 rowsA010W011B192T256

theorem rowsA010W011 : Rows grid tA010W011 10 11 0 256 :=
  rows_join (l:=0) (m:=128) (u:=256) rowsA010W011B000T128 rowsA010W011B128T256

private theorem allMassA010W011 : ∀ j : Fin 32,
    7615 ≤ phaseMass grid tA010W011 (j.val*8) 8 := by
  rintro ⟨j,hj⟩
  interval_cases j
  · exact massA010W011I00
  · exact massA010W011I01
  · exact massA010W011I02
  · exact massA010W011I03
  · exact massA010W011I04
  · exact massA010W011I05
  · exact massA010W011I06
  · exact massA010W011I07
  · exact massA010W011I08
  · exact massA010W011I09
  · exact massA010W011I10
  · exact massA010W011I11
  · exact massA010W011I12
  · exact massA010W011I13
  · exact massA010W011I14
  · exact massA010W011I15
  · exact massA010W011I16
  · exact massA010W011I17
  · exact massA010W011I18
  · exact massA010W011I19
  · exact massA010W011I20
  · exact massA010W011I21
  · exact massA010W011I22
  · exact massA010W011I23
  · exact massA010W011I24
  · exact massA010W011I25
  · exact massA010W011I26
  · exact massA010W011I27
  · exact massA010W011I28
  · exact massA010W011I29
  · exact massA010W011I30
  · exact massA010W011I31

theorem leafA010W011 : Covered grid 7615 10 11 :=
  .leaf 10 11 (by decide) tA010W011 (by decide) (by decide) rowsA010W011
    32 8 (by decide) (by decide) allMassA010W011

end EHP.Certificates.SexticProjectedPhase.F350_475
