module TLS.Negative.InternalGet

open TLS.Types
module Public = TLS.Interface

let forbidden_parent_read : Public.query =
  Public.GetOutput 0 {handle_name=ES; handle_algorithm=SHA256}
