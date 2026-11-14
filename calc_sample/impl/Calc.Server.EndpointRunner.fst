module Calc.Server.EndpointRunner

#lang-pulse

open Pulse.Lib.Pervasives

module Endpoint = Calc.Server.Endpoint
module SZ = FStar.SizeT
module TCP = Common.TCP
module PD = Common.ProtocolDriver

fn run_channel_endpoint
  (ch:TCP.channel)
  (fuel:SZ.t)
requires TCP.is_channel ch Endpoint.calc_empty_bytes Endpoint.calc_empty_bytes
returns result:PD.driver_run_result
ensures emp
{
  Endpoint.run_channel_endpoint_impl ch fuel
}
