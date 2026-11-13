module TLS.Negative.SimulatorRead

open TLS.Types
module H = TLS.Handles
module Ideal = TLS.OutputFunctionality

let early_traffic : H.output_handle =
  H.Expand CET [] (H.Extract ES H.ZeroSalt (H.NoPSK SHA256)) []

let forbidden_simulator_read : Ideal.simulator_request =
  Ideal.Binder early_traffic
