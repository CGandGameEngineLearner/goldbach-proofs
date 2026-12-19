module

public import EHP.Certificates.Generated.SexticProjectedPhase.F475_575.RowsA032W011I224
public import EHP.Certificates.Generated.SexticProjectedPhase.F475_575.RowsA032W011I240
public import EHP.Certificates.Generated.SexticProjectedPhase.F475_575.MassA032W011I24
public import EHP.Certificates.Generated.SexticProjectedPhase.F475_575.MassA032W011I28

@[expose] public section
namespace EHP.Certificates.SexticProjectedPhase.F475_575
open EHP.Certificates.SexticPhase

set_option Elab.async false
set_option maxHeartbeats 50000000
set_option maxRecDepth 60000

private theorem rowsA032W011B000T032 : Rows grid tA032W011 32 11 0 32 :=
  rows_join (l:=0) (m:=16) (u:=32) blockA032W011I000 blockA032W011I016

private theorem rowsA032W011B032T064 : Rows grid tA032W011 32 11 32 64 :=
  rows_join (l:=32) (m:=48) (u:=64) blockA032W011I032 blockA032W011I048

private theorem rowsA032W011B064T096 : Rows grid tA032W011 32 11 64 96 :=
  rows_join (l:=64) (m:=80) (u:=96) blockA032W011I064 blockA032W011I080

private theorem rowsA032W011B096T128 : Rows grid tA032W011 32 11 96 128 :=
  rows_join (l:=96) (m:=112) (u:=128) blockA032W011I096 blockA032W011I112

private theorem rowsA032W011B128T160 : Rows grid tA032W011 32 11 128 160 :=
  rows_join (l:=128) (m:=144) (u:=160) blockA032W011I128 blockA032W011I144

private theorem rowsA032W011B160T192 : Rows grid tA032W011 32 11 160 192 :=
  rows_join (l:=160) (m:=176) (u:=192) blockA032W011I160 blockA032W011I176

private theorem rowsA032W011B192T224 : Rows grid tA032W011 32 11 192 224 :=
  rows_join (l:=192) (m:=208) (u:=224) blockA032W011I192 blockA032W011I208

private theorem rowsA032W011B224T256 : Rows grid tA032W011 32 11 224 256 :=
  rows_join (l:=224) (m:=240) (u:=256) blockA032W011I224 blockA032W011I240

private theorem rowsA032W011B000T064 : Rows grid tA032W011 32 11 0 64 :=
  rows_join (l:=0) (m:=32) (u:=64) rowsA032W011B000T032 rowsA032W011B032T064

private theorem rowsA032W011B064T128 : Rows grid tA032W011 32 11 64 128 :=
  rows_join (l:=64) (m:=96) (u:=128) rowsA032W011B064T096 rowsA032W011B096T128

private theorem rowsA032W011B128T192 : Rows grid tA032W011 32 11 128 192 :=
  rows_join (l:=128) (m:=160) (u:=192) rowsA032W011B128T160 rowsA032W011B160T192

private theorem rowsA032W011B192T256 : Rows grid tA032W011 32 11 192 256 :=
  rows_join (l:=192) (m:=224) (u:=256) rowsA032W011B192T224 rowsA032W011B224T256

private theorem rowsA032W011B000T128 : Rows grid tA032W011 32 11 0 128 :=
  rows_join (l:=0) (m:=64) (u:=128) rowsA032W011B000T064 rowsA032W011B064T128

private theorem rowsA032W011B128T256 : Rows grid tA032W011 32 11 128 256 :=
  rows_join (l:=128) (m:=192) (u:=256) rowsA032W011B128T192 rowsA032W011B192T256

theorem rowsA032W011 : Rows grid tA032W011 32 11 0 256 :=
  rows_join (l:=0) (m:=128) (u:=256) rowsA032W011B000T128 rowsA032W011B128T256

private theorem allMassA032W011 : ∀ j : Fin 32,
    7615 ≤ phaseMass grid tA032W011 (j.val*8) 8 := by
  rintro ⟨j,hj⟩
  interval_cases j
  · exact massA032W011I00
  · exact massA032W011I01
  · exact massA032W011I02
  · exact massA032W011I03
  · exact massA032W011I04
  · exact massA032W011I05
  · exact massA032W011I06
  · exact massA032W011I07
  · exact massA032W011I08
  · exact massA032W011I09
  · exact massA032W011I10
  · exact massA032W011I11
  · exact massA032W011I12
  · exact massA032W011I13
  · exact massA032W011I14
  · exact massA032W011I15
  · exact massA032W011I16
  · exact massA032W011I17
  · exact massA032W011I18
  · exact massA032W011I19
  · exact massA032W011I20
  · exact massA032W011I21
  · exact massA032W011I22
  · exact massA032W011I23
  · exact massA032W011I24
  · exact massA032W011I25
  · exact massA032W011I26
  · exact massA032W011I27
  · exact massA032W011I28
  · exact massA032W011I29
  · exact massA032W011I30
  · exact massA032W011I31

theorem leafA032W011 : Covered grid 7615 32 11 :=
  .leaf 32 11 (by decide) tA032W011 (by decide) (by decide) rowsA032W011
    32 8 (by decide) (by decide) allMassA032W011

end EHP.Certificates.SexticProjectedPhase.F475_575
