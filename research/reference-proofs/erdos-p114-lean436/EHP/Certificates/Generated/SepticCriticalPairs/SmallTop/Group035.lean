module

public import EHP.Certificates.Generated.SepticCriticalPairs.SmallTop.Group031

@[expose] public section
namespace EHP.Certificates.SepticCriticalPairs.SmallTop
open CriticalPair

set_option Elab.async false
set_option maxRecDepth 48000
set_option maxHeartbeats 90000000

theorem box3302 : BoxCovered ⟨⟨2048,2560⟩,⟨3328,3584⟩⟩ :=
  ⟨(.branch (.branch (.branch (.leaf ⟨3634,2417,353,-4657,-4975⟩) (.leaf ⟨3626,2304,482,-4626,-5073⟩) (.leaf ⟨3623,2350,299,-4606,-4961⟩) (.leaf ⟨3615,2244,423,-4579,-5058⟩)) (.branch (.leaf ⟨3618,2188,597,-4591,-5163⟩) (.leaf ⟨3609,2069,701,-4554,-5243⟩) (.leaf ⟨3607,2133,541,-4549,-5146⟩) (.leaf ⟨3598,2020,644,-4517,-5225⟩)) (.branch (.leaf ⟨3611,2284,248,-4556,-4950⟩) (.leaf ⟨3603,2184,369,-4534,-5045⟩) (.leaf ⟨3598,2220,189,-4507,-4940⟩) (.leaf ⟨3592,2125,323,-4489,-5034⟩)) (.branch (.leaf ⟨3596,2079,486,-4508,-5131⟩) (.leaf ⟨3587,1972,588,-4479,-5210⟩) (.leaf ⟨3584,2026,435,-4467,-5119⟩) (.leaf ⟨3576,1924,535,-4442,-5196⟩))) (.branch (.branch (.leaf ⟨3599,1948,794,-4516,-5315⟩) (.leaf ⟨3589,1827,874,-4476,-5379⟩) (.leaf ⟨3589,1906,734,-4482,-5297⟩) (.outside)) (.outside) (.outside) (.outside)) (.branch (.branch (.leaf ⟨3586,2157,141,-4459,-4933⟩) (.leaf ⟨3580,2067,276,-4445,-5024⟩) (.leaf ⟨3574,2095,97,-4412,-4928⟩) (.leaf ⟨3568,2011,223,-4401,-5017⟩)) (.branch (.leaf ⟨3573,1973,386,-4427,-5108⟩) (.outside) (.outside) (.outside)) (.branch (.leaf ⟨3562,2032,74,-4366,-4924⟩) (.outside) (.outside) (.outside)) (.outside)) (.outside)), by decide +kernel⟩

theorem box3303 : BoxCovered ⟨⟨2560,3072⟩,⟨3328,3584⟩⟩ :=
  ⟨(.outside), by decide +kernel⟩

theorem box331 : BoxCovered ⟨⟨3072,4096⟩,⟨3072,3584⟩⟩ :=
  ⟨(.outside), by decide +kernel⟩

theorem box332 : BoxCovered ⟨⟨2048,3072⟩,⟨3584,4096⟩⟩ :=
  ⟨(.outside), by decide +kernel⟩

theorem box333 : BoxCovered ⟨⟨3072,4096⟩,⟨3584,4096⟩⟩ :=
  ⟨(.outside), by decide +kernel⟩

end EHP.Certificates.SepticCriticalPairs.SmallTop
